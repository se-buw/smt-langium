import { describe, expect, it } from 'vitest';
import { AstUtils } from 'langium';
import {
    isApplication, isDeclareConst, isDeclareDatatypes, isLetTerm, isMatchTerm, isQualifiedIdentifier, isStringConstant,
    type Assert, type DeclareConst, type Echo
} from '../src/index.js';
import { limitNesting } from '../src/smt-parser.js';
import { parse, syntaxErrors } from './helpers.js';

// Syntax reference: SMT-LIB 2.7, Appendix B, and Z3's smt2parser.cpp / smt2scanner.cpp.

describe('accepts valid SMT-LIB 2.7 syntax', () => {
    const cases: Array<[string, string]> = [
        ['empty script', ''],
        ['comments', '; a comment\n(check-sat) ; trailing'],
        ['all spec constants', '(get-value (0 42 3.14 #xFF #b0101 "str" "with ""quotes"""))'],
        ['quoted symbols', '(declare-const |hello world| Int)\n(assert (> |hello world| 0))'],
        ['multi-line quoted symbol', '(set-info :source |line one\nline two|)'],
        ['multi-line string', '(echo "line one\nline two")'],
        ['indexed identifiers', '(declare-const x (_ BitVec 8))(assert (= ((_ extract 3 0) x) #x0))'],
        ['qualified identifiers', '(assert (= ((as const (Array Int Int)) 0) ((as const (Array Int Int)) 0)))'],
        ['let', '(assert (let ((a 1) (b 2)) (< a b)))'],
        ['quantifiers with patterns', '(declare-fun f (Int) Int)(assert (forall ((x Int)) (! (> (f x) 0) :pattern ((f x)) :qid q)))'],
        ['empty pattern (2.7)', '(declare-fun p (Int) Bool)(assert (forall ((x Int)) (! (p x) :pattern ())))'],
        ['lambda (2.7)', '(define-const f (Array Int Int) (lambda ((x Int)) (+ x 1)))'],
        ['match with wildcard (2.7)', '(declare-datatype L ((nil) (cons (hd Int) (tl L))))(declare-const l L)(assert (match l ((nil true) ((cons h _) (> h 0)))))'],
        ['annotations', '(assert (! true :named a1))'],
        ['declare-sort-parameter (2.7)', '(declare-sort-parameter A)'],
        ['define-const (2.7)', '(define-const c Int 5)'],
        ['check-sat-assuming with terms (2.7)', '(declare-const p Bool)(check-sat-assuming (p (not p) (and p p)))'],
        ['datatypes 2.6', '(declare-datatypes ((List 1) (Tree 0)) ((par (T) ((nil) (cons (hd T) (tl (List T))))) ((leaf) (node (l Tree) (r Tree)))))'],
        ['declare-datatype with bare constructors', '(declare-datatype Color (red green blue))'],
        ['Z3 legacy datatypes', '(declare-datatypes () ((Color red green (rgb (r Int) (g Int) (b Int)))))'],
        ['Z3 legacy parametric datatypes', '(declare-datatypes (T) ((Lst nil (cons (hd T) (tl Lst)))))'],
        ['define-funs-rec', '(define-funs-rec ((ev ((n Int)) Bool) (od ((n Int)) Bool)) ((ite (= n 0) true (od (- n 1))) (ite (= n 0) false (ev (- n 1)))))'],
        ['define-fun-rec', '(define-fun-rec fact ((n Int)) Int (ite (<= n 0) 1 (* n (fact (- n 1)))))'],
        ['define-sort', '(define-sort Arr (X) (Array Int X))(declare-const a (Arr Bool))'],
        ['declare-sort with and without arity', '(declare-sort U 0)(declare-sort V)'],
        ['push and pop with and without numeral', '(push 1)(pop 1)(push)(pop)'],
        ['info and options', '(set-info :smt-lib-version 2.7)(set-option :produce-models true)(get-option :produce-models)(get-info :reason-unknown)'],
        ['simple commands', '(check-sat)(get-model)(get-assertions)(get-assignment)(get-proof)(get-unsat-core)(get-unsat-assumptions)(reset-assertions)(reset)(exit)'],
        ['Z3 optimization', '(declare-const x Int)(maximize x)(minimize (+ x 1) :id o)(assert-soft (> x 2) :weight 3 :id g)(get-objectives)'],
        ['Z3 tactics', '(check-sat-using (then simplify solve-eqs smt))(apply (using-params simplify :som true))'],
        ['Z3 eval and simplify', '(eval (+ 1 2) :completion true)(simplify (+ 1 2))'],
        ['Z3 fixedpoint', '(declare-rel R (Int Int))(declare-var v Int)(rule (=> (R v 1) (R 1 v)) r1)(query R :print-answer true)'],
        ['Z3 generic commands', '(help)(include "other.smt2")(get-proof-graph)'],
        ['Z3 block comments', '#| block\n comment |#(check-sat)'],
        ['Z3 negative numerals', '(assert (= -5 (- 5)))'],
        ['Z3 parenthesized nullary sort', '(declare-sort U 0)(declare-fun f ((U)) Int)'],
        ['Z3 command names as symbols', '(declare-const eval Int)(declare-const query Int)(assert (= eval query))'],
        ['Z3 comma in symbols and keywords', '(declare-datatypes () ((Guest a, b, c, d, e)))(set-info :a,b c,d)'],
        ['lambda as a name (pre 2.7)', '(declare-fun lambda () Int)'],
        ['reserved words inside s-expressions', '(set-info :notes (assert check-sat _ !))'],
    ];
    for (const [name, text] of cases) {
        it(name, async () => {
            const document = await parse(text, false);
            expect(syntaxErrors(document)).toEqual([]);
        });
    }
});

describe('rejects invalid syntax', () => {
    const cases: Array<[string, string]> = [
        ['unbalanced parenthesis', '(assert (> x 0)'],
        ['application without arguments', '(assert (f))'],
        ['let without bindings', '(assert (let () true))'],
        ['annotation without attributes', '(assert (! true))'],
        ['backslash in quoted symbol', '(declare-const |a\\b| Int)'],
        ['unterminated string', '(echo "abc)'],
        ['bare keyword as command', '(:named x)'],
    ];
    for (const [name, text] of cases) {
        it(name, async () => {
            const document = await parse(text, false);
            expect(syntaxErrors(document).length).toBeGreaterThan(0);
        });
    }
});

describe('builds the expected AST', () => {
    it('unquotes quoted symbols', async () => {
        const document = await parse('(declare-const |a b| Int)(declare-const |c| Int)', false);
        const names = document.parseResult.value.commands.filter(isDeclareConst).map(c => (c as DeclareConst).name);
        expect(names).toEqual(['a b', 'c']);
    });

    it('unescapes string literals', async () => {
        const document = await parse('(echo "say ""hi""")', false);
        expect((document.parseResult.value.commands[0] as Echo).text).toBe('say "hi"');
        const doc2 = await parse('(assert (= "a""b" "c"))', false);
        const strings = AstUtils.streamAst(doc2.parseResult.value).filter(isStringConstant).map(s => s.value).toArray();
        expect(strings).toEqual(['a"b', 'c']);
    });

    it('parses term structure', async () => {
        const document = await parse('(assert (let ((x 1)) (match y ((a (as nil L))))))', false);
        const term = (document.parseResult.value.commands[0] as Assert).term;
        expect(isLetTerm(term)).toBe(true);
        const nodes = AstUtils.streamAst(term).toArray();
        expect(nodes.some(isMatchTerm)).toBe(true);
        expect(nodes.some(isQualifiedIdentifier)).toBe(true);
    });

    it('distinguishes the two declare-datatypes forms', async () => {
        const document = await parse('(declare-datatypes ((A 0)) (((a))))(declare-datatypes () ((B b)))', false);
        const [modern, legacy] = document.parseResult.value.commands.filter(isDeclareDatatypes);
        expect(modern.legacy).toBe(false);
        expect(modern.sorts.map(s => s.name)).toEqual(['A']);
        expect(legacy.legacy).toBe(true);
        expect(legacy.legacyDatatypes.map(d => d.name)).toEqual(['B']);
    });

    it('applies indexed identifiers', async () => {
        const document = await parse('(assert ((_ extract 3 0) x))', false);
        const app = (document.parseResult.value.commands[0] as Assert).term;
        expect(isApplication(app)).toBe(true);
    });
});

describe('deeply nested terms', () => {
    it('skips terms nested beyond the limit and keeps offsets', () => {
        const depth = 300;
        const text = '(assert ' + '(and a '.repeat(depth) + 'b' + ')'.repeat(depth) + ')';
        const { text: limited, truncated } = limitNesting(text, 160);
        expect(limited.length).toBe(text.length);
        expect(truncated.length).toBe(1);
        expect(limited.slice(truncated[0].start, truncated[0].start + 5)).toBe('@deep');
    });

    it('parses machine-generated depth without crashing', async () => {
        const depth = 2000;
        const document = await parse('(declare-const a Bool)(declare-const b Bool)(assert ' + '(and a '.repeat(depth) + 'b' + ')'.repeat(depth) + ')');
        expect(syntaxErrors(document)).toEqual([]);
        const messages = document.diagnostics?.map(d => d.message) ?? [];
        expect(messages.some(m => m.includes('nested too deeply'))).toBe(true);
        expect(document.diagnostics?.filter(d => d.severity === 1)).toEqual([]);
    });

    it('does not count parentheses in strings, quoted symbols and comments', () => {
        const text = '(echo "((((((") ; ((((((\n(declare-const |((((| Int)';
        expect(limitNesting(text, 2).truncated).toEqual([]);
    });
});
