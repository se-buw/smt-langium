import { describe, expect, it } from 'vitest';
import { AstUtils } from 'langium';
import { isAssert, type Term } from '../src/index.js';
import { sortToString } from '../src/typing/sorts.js';
import { errorsOf, parse, services } from './helpers.js';

/** Sort of the term of the last `assert`, or of the given term text wrapped in `(assert ...)`. */
async function sortOf(declarations: string, term: string): Promise<string> {
    const document = await parse(`${declarations}\n(assert ${term})`);
    const asserts = document.parseResult.value.commands.filter(isAssert);
    const t = asserts[asserts.length - 1].term as Term;
    return sortToString(services.typing.SortChecker.sortOf(t));
}

describe('infers sorts', () => {
    const cases: Array<[string, string, string]> = [
        ['', '42', 'Int'],
        ['', '1.5', 'Real'],
        ['', '#xFF', '(_ BitVec 8)'],
        ['', '#b101', '(_ BitVec 3)'],
        ['', '"abc"', 'String'],
        ['', '(+ 1 2)', 'Int'],
        ['', '(+ 1 2.0)', 'Real'],
        ['', '(/ 1 2)', 'Real'],
        ['(declare-const x (_ BitVec 8))', '(concat x #x0)', '(_ BitVec 12)'],
        ['(declare-const x (_ BitVec 8))', '((_ extract 6 2) x)', '(_ BitVec 5)'],
        ['(declare-const x (_ BitVec 8))', '((_ zero_extend 8) x)', '(_ BitVec 16)'],
        ['', '(_ bv5 32)', '(_ BitVec 32)'],
        ['(declare-const a (Array Int Bool))', '(select a 1)', 'Bool'],
        ['(declare-const a (Array Int Bool))', '(store a 1 true)', '(Array Int Bool)'],
        ['', '((as const (Array Int Real)) 0.0)', '(Array Int Real)'],
        ['', '(str.len "abc")', 'Int'],
        ['', '(str.to_re "a")', 'RegLan'],
        ['', '(ite true 1 2)', 'Int'],
        ['', '(let ((x 1)) (+ x x))', 'Int'],
        ['', '(lambda ((x Int)) (> x 0))', '(Array Int Bool)'],
        ['(declare-datatype L (par (T) ((nil) (cons (hd T) (tl (L T))))))(declare-const l (L Int))', '(hd l)', 'Int'],
        ['(declare-datatype L (par (T) ((nil) (cons (hd T) (tl (L T))))))', '(cons 1 (as nil (L Int)))', '(L Int)'],
        ['(declare-datatype L (par (T) ((nil) (cons (hd T) (tl (L T))))))(declare-const l (L Int))', '(match l ((nil 0) ((cons h t) h)))', 'Int'],
        ['(define-sort Word () (_ BitVec 16))(declare-const w Word)', '(bvadd w w)', '(_ BitVec 16)'],
        ['', '(fp.add RNE ((_ to_fp 8 24) RNE 1.0) ((_ to_fp 8 24) RNE 2.0))', '(_ FloatingPoint 8 24)'],
        ['(declare-const f Float32)', '(fp.abs f)', '(_ FloatingPoint 8 24)'],
        ['(declare-const s (Seq Int))', '(seq.len s)', 'Int'],
    ];
    for (const [declarations, term, expected] of cases) {
        it(`${term} : ${expected}`, async () => {
            expect(await sortOf(declarations, term)).toBe(expected);
        });
    }
});

describe('reports sort errors', () => {
    const cases: Array<[string, string, string]> = [
        ['non-Boolean assertion', '(assert 1)', 'Assertion must be of sort Bool, but has sort Int.'],
        ['wrong argument sort', '(assert (and true 1))', "Argument 2 of 'and' has sort Int, expected Bool."],
        ['mixing Bool and Int', '(assert (+ 1 true))', "No signature of '+' accepts arguments of sorts (Int Bool)"],
        ['bit-vector width mismatch', '(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 4))(assert (= (bvadd x y) x))', "Argument 2 of 'bvadd' has sort (_ BitVec 4), expected (_ BitVec 8)."],
        ['wrong arity of user function', '(declare-fun f (Int) Int)(assert (> (f 1 2) 0))', "'f' expects 1 argument(s) but got 2."],
        ['function used as constant', '(declare-fun f (Int) Int)(assert (> f 0))', "'f' is a function of 1 argument(s) and cannot be used as a constant."],
        ['wrong argument of user function', '(declare-fun f (Int) Int)(assert (> (f true) 0))', "Argument 1 of 'f' has sort Bool, expected Int."],
        ['wrong define-fun body', '(define-fun f () Int true)', "Body of 'f' must be of sort Int, but has sort Bool."],
        ['equality of different sorts', '(declare-const s String)(assert (= s 1))', "Argument 2 of '=' has sort Int, expected String."],
        ['ite branches', '(assert (= 1 (ite true 1 "a")))', "Argument 3 of 'ite' has sort String, expected Int."],
        ['quantifier body', '(assert (forall ((x Int)) (+ x 1)))', 'Quantifier body must be of sort Bool, but has sort Int.'],
        ['array index', '(declare-const a (Array Int Int))(assert (= (select a true) 0))', 'Index 1 has sort Bool, expected Int.'],
        ['missing indices', '(declare-const x (_ BitVec 8))(assert (= (extract x) x))', "'extract' is an indexed identifier and must be written as (_ extract ...)."],
        ['wrong number of indices', '(declare-const x (_ BitVec 8))(assert (= ((_ extract 3) x) x))', "'extract' expects 2 index(es) but got 1."],
        ['qualified sort mismatch', '(declare-const x Int)(assert (= (as x Bool) true))', "'x' has sort Int, which does not match the qualified sort Bool."],
        ['match case sorts differ', '(declare-datatype O ((n) (s (v Int))))(declare-const o O)(assert (= 0 (match o ((n 0) ((s v) true)))))', 'All cases of \'match\' must have the same sort'],
        ['constructor arity in pattern', '(declare-datatype O ((n) (s (v Int))))(declare-const o O)(assert (match o ((n true) ((s a b) true))))', "Constructor 's' has 1 field(s), but the pattern binds 2."],
        ['check-sat-assuming', '(check-sat-assuming (1))', 'Assumption must be of sort Bool, but has sort Int.'],
        ['objective sort', '(maximize true)', 'Objective must be of sort Int, Real or a bit-vector, found Bool.'],
    ];
    for (const [name, text, message] of cases) {
        it(name, async () => {
            const errors = await errorsOf(text);
            expect(errors.some(e => e.includes(message)), `errors: ${JSON.stringify(errors)}`).toBe(true);
        });
    }
});

describe('accepts well-sorted scripts (no false positives)', () => {
    const cases: Array<[string, string]> = [
        ['Int to Real coercion like Z3', '(declare-const r Real)(assert (> r 1))(assert (= (+ r 1) 2))(define-fun f () Real 1)'],
        ['chainable and variadic operators', '(assert (< 1 2 3))(assert (distinct 1 2 3))(assert (and true true true))(assert (= 1 1 1))'],
        ['unary minus and n-ary arithmetic', '(assert (= (- 5) (+ 1 2 3 (* 2 2 2))))'],
        ['polymorphic datatypes', `(declare-datatypes ((Pair 2)) ((par (A B) ((mk (fst A) (snd B))))))
            (declare-const p (Pair Int Bool))(assert (snd p))(assert (= (fst p) 1))(assert (= p (mk 1 true)))`],
        ['array-valued constants applied like functions (Z3)', '(declare-const a (Array Int Int))(assert (= (a 1) 2))'],
        ['multi-dimensional arrays (Z3)', '(declare-const m (Array Int Int Bool))(assert (select m 1 2))(assert (= (store m 1 2 false) m))'],
        ['strings and regular expressions', '(declare-const s String)(assert (str.in_re (str.++ s "x") (re.+ (re.range "a" "z"))))(assert (= (str.len s) 3))'],
        ['sequences', '(declare-const s (Seq Int))(assert (= (seq.len (seq.++ s (seq.unit 1))) 2))'],
        ['floating point', '(declare-const x Float64)(assert (fp.isNormal (fp.mul RNE x x)))(assert (fp.eq x (fp #b0 #b00000000000 #x0000000000000)))'],
        ['bit-vectors', '(declare-const x (_ BitVec 32))(assert (bvult (bvshl x #x00000001) (bvnot x)))(assert (= ((_ rotate_left 3) x) x))'],
        ['bv2nat and int2bv', '(declare-const x (_ BitVec 8))(assert (= (bv2nat x) 3))(assert (= ((_ int2bv 8) 3) x))'],
        ['let and named terms', '(assert (let ((a 1)) (! (> a 0) :named pos)))(check-sat-assuming (pos))'],
        ['testers', '(declare-datatype O ((n) (s (v Int))))(declare-const o O)(assert (or (is-n o) ((_ is s) o)))'],
        ['pseudo-Boolean (Z3)', '(declare-const a Bool)(declare-const b Bool)(assert ((_ pbeq 2 1 1) a b))(assert ((_ at-most 1) a b))'],
        ['legacy unary pattern (Z3)', '(declare-fun f (Int Int) Int)(assert (forall ((x Int) (y Int)) (! (> (f x y) 0) :pattern (f x y))))'],
        ['Z3 predefined List', '(declare-const l (List Int))(assert (= (head l) 1))(assert (= l (insert 1 (as nil (List Int)))))'],
        ['user List shadows the predefined one', '(declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))(declare-const l List)(assert (= (hd l) 1))'],
        ['declare-sort-parameter (2.7)', '(declare-sort-parameter A)(declare-fun f (A) A)(declare-const x Int)(assert (= (f x) x))'],
        ['HO application (2.7)', '(declare-const f (-> Int Int))(assert (= (@ f 1) 2))'],
        ['define-funs-rec', '(define-funs-rec ((len ((l (List Int))) Int)) ((ite (is-nil l) 0 (+ 1 (len (tail l))))))'],
        ['unknown sorts stay quiet', '(declare-const x Int)(assert (> (some-unknown x) 0))'],
    ];
    for (const [name, text] of cases) {
        it(name, async () => {
            const errors = (await errorsOf(text)).filter(e => !e.startsWith('Unknown symbol'));
            expect(errors).toEqual([]);
        });
    }
});

describe('sort analysis is cached and complete', () => {
    it('computes a sort for every term', async () => {
        const document = await parse('(declare-const x Int)(assert (let ((y (+ x 1))) (forall ((z Int)) (> (* y z) 0))))');
        const analysis = services.typing.SortChecker.analyze(document);
        const terms = AstUtils.streamAst(document.parseResult.value).filter(n => /Constant|Identifier|Application|Term$/.test(n.$type)).toArray();
        for (const term of terms) {
            if (term.$container?.$type === 'Application' && (term.$container as { function?: unknown }).function === term) continue;
            expect(analysis.sortOf(term as Term), term.$type).toBeDefined();
        }
    });
});
