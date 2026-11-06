import { describe, expect, it } from 'vitest';
import { AstUtils } from 'langium';
import { isSimpleIdentifier, type SimpleIdentifier } from '../src/index.js';
import { check, errorsOf, parse } from './helpers.js';

/** Targets ($type) of all simple identifiers named `name`, in document order. */
async function targetsOf(text: string, name: string): Promise<Array<string | undefined>> {
    const document = await parse(text);
    return AstUtils.streamAst(document.parseResult.value)
        .filter((n): n is SimpleIdentifier => isSimpleIdentifier(n) && n.symbol.$refText === name)
        .map(n => n.symbol.ref?.$type)
        .toArray();
}

describe('global declarations', () => {
    it('resolves declared constants, functions and sorts', async () => {
        expect(await errorsOf(`
            (declare-sort U 0)
            (declare-const x U)
            (declare-fun f (U) Int)
            (define-fun g ((y U)) Int (f y))
            (assert (> (g x) 0))`)).toEqual([]);
    });

    it('reports unknown symbols with a suggestion', async () => {
        const errors = await errorsOf('(declare-const counter Int)(assert (> countr 0))');
        expect(errors).toEqual(["Unknown symbol 'countr'. Did you mean 'counter'?"]);
    });

    it('requires declaration before use', async () => {
        const errors = await errorsOf('(assert (> x 0))\n(declare-const x Int)');
        expect(errors).toHaveLength(1);
        expect(errors[0]).toContain("'x' is used before its declaration (line 2)");
    });

    it('allows recursion in define-fun-rec but not in define-fun', async () => {
        expect(await errorsOf('(define-fun-rec f ((n Int)) Int (ite (= n 0) 0 (f (- n 1))))')).toEqual([]);
        const errors = await errorsOf('(define-fun f ((n Int)) Int (f n))');
        expect(errors[0]).toContain("'f' is used before its declaration");
    });

    it('allows mutual recursion in define-funs-rec', async () => {
        expect(await errorsOf(`(define-funs-rec ((ev ((n Int)) Bool) (od ((n Int)) Bool))
            ((ite (= n 0) true (od (- n 1))) (ite (= n 0) false (ev (- n 1)))))`)).toEqual([]);
    });

    it('allows recursive and mutually recursive datatypes', async () => {
        expect(await errorsOf(`
            (declare-datatypes ((Tree 0) (Forest 0))
              (((node (val Int) (children Forest)))
               ((empty) (cons (head Tree) (tail Forest)))))
            (declare-const t Tree)
            (assert (= (val t) 1))`)).toEqual([]);
    });

    it('treats |x| and x as the same symbol', async () => {
        expect(await errorsOf('(declare-const |x| Int)(assert (> x 0))')).toEqual([]);
    });

    it('keeps sorts and functions in separate namespaces', async () => {
        expect(await errorsOf('(declare-sort S 0)(declare-const S S)(assert (= S S))')).toEqual([]);
    });

    it('does not see declarations of other documents', async () => {
        await parse('(declare-const shared Int)');
        expect(await errorsOf('(assert (> shared 0))')).toEqual(["Unknown symbol 'shared'."]);
    });
});

describe('assertion stack', () => {
    it('removes declarations on pop', async () => {
        const errors = await errorsOf('(push 1)\n(declare-const x Int)\n(pop 1)\n(assert (> x 0))');
        expect(errors).toHaveLength(1);
        expect(errors[0]).toContain('removed at line 3');
    });

    it('keeps declarations of outer levels', async () => {
        expect(await errorsOf('(declare-const x Int)(push)(declare-const y Int)(assert (> x y))(pop)(assert (> x 0))')).toEqual([]);
    });

    it('supports pop with several levels', async () => {
        const errors = await errorsOf('(push 2)(declare-const x Int)(pop 2)(assert (> x 0))');
        expect(errors[0]).toContain('removed');
    });

    it('keeps declarations with :global-declarations', async () => {
        expect(await errorsOf('(set-option :global-declarations true)(push)(declare-const x Int)(pop)(assert (> x 0))')).toEqual([]);
    });

    it('reset removes everything; reset-assertions removes non-global declarations', async () => {
        expect((await errorsOf('(declare-const x Int)(reset)(assert (> x 0))'))[0]).toContain('removed');
        expect((await errorsOf('(declare-const x Int)(reset-assertions)(assert (> x 0))'))[0]).toContain('removed');
        expect(await errorsOf('(set-option :global-declarations true)(declare-const x Int)(reset-assertions)(assert (> x 0))')).toEqual([]);
    });

    it('allows redeclaration after pop', async () => {
        expect(await errorsOf('(push)(declare-const x Int)(pop)(declare-const x Bool)(assert x)')).toEqual([]);
    });

    it('reports popping too many levels', async () => {
        expect(await errorsOf('(push 1)(pop 2)')).toContain('Cannot pop 2 levels: only 1 level(s) have been pushed.');
        expect(await errorsOf('(pop)')).toContain('Cannot pop: the assertion stack has no pushed levels.');
    });
});

describe('local binders', () => {
    it('resolves function parameters in the body only', async () => {
        expect(await targetsOf('(define-fun f ((x Int)) Int x)', 'x')).toEqual(['SortedVar']);
        expect(await errorsOf('(define-fun f ((x Int)) Int x)(assert (> x 0))')).toHaveLength(1);
    });

    it('lets local variables shadow globals', async () => {
        expect(await targetsOf('(declare-const x Bool)(assert (forall ((x Int)) (> x 0)))(assert x)', 'x')).toEqual(['SortedVar', 'DeclareConst']);
    });

    it('binds let variables in parallel', async () => {
        // The inner `x` in the second binding refers to the outer x, not the first binding.
        expect(await targetsOf('(declare-const x Int)(assert (let ((x 1) (y x)) (> x y)))', 'x')).toEqual(['DeclareConst', 'VarBinding']);
    });

    it('nests let and quantifier scopes', async () => {
        expect(await errorsOf('(assert (forall ((a Int)) (let ((b (+ a 1))) (exists ((c Int)) (> c b)))))')).toEqual([]);
    });

    it('binds match pattern variables in the case body', async () => {
        const text = `(declare-datatype L ((nil) (cons (hd Int) (tl L))))
            (declare-const l L)
            (assert (match l ((nil true) ((cons h t) (> h 0)) (other false))))`;
        expect(await errorsOf(text)).toEqual([]);
        expect(await targetsOf(text, 'h')).toEqual(['PatternVariable']);
        // `nil` is a constructor, not a variable binding.
        expect(await targetsOf(text + '(assert (match l ((nil (= l nil)) (x true))))', 'nil')).toEqual(['ConstructorDec']);
    });

    it('resolves sort parameters of par, define-sort and legacy datatypes', async () => {
        expect(await errorsOf(`
            (declare-datatype Pair (par (A B) ((mk-pair (first A) (second B)))))
            (define-sort Map (K V) (Array K V))
            (declare-datatypes (T) ((Lst nil (cons (hd T) (tl Lst)))))
            (declare-const m (Map Int Bool))
            (declare-const p (Pair Int Bool))
            (declare-const q (Lst Int))`)).toEqual([]);
        expect((await errorsOf('(define-sort Map (K V) (Array K W))'))[0]).toContain("Unknown sort 'W'");
    });
});

describe('datatype symbols and builtins', () => {
    it('resolves constructors, selectors and testers', async () => {
        expect(await errorsOf(`
            (declare-datatype Opt ((none) (some (val Int))))
            (declare-const o Opt)
            (assert ((_ is some) o))
            (assert (is-some o))
            (assert (= (val o) 1))
            (assert (not (= o none)))`)).toEqual([]);
        expect(await errorsOf('(declare-datatype Opt ((none) (some (val Int))))(declare-const o Opt)(assert ((_ is val) o))'))
            .toContain("'val' is not a datatype constructor.");
    });

    it('resolves theory symbols and indexed families', async () => {
        expect(await errorsOf(`
            (declare-const x (_ BitVec 8))
            (assert (= (bvadd x (_ bv1 8)) ((_ zero_extend 4) #x0)))
            (declare-const s String)
            (assert (str.in_re s (re.* (str.to_re "ab"))))
            (assert (fp.lt ((_ to_fp 8 24) RNE 1.5) (_ +zero 8 24)))
            (declare-const a (Array Int Int))
            (assert (= (select (store a 1 2) 1) 2))`)).toEqual([]);
    });

    it('lets user declarations take precedence over Z3 builtins', async () => {
        expect(await targetsOf('(declare-fun union (Int Int) Int)(assert (> (union 1 2) 0))', 'union')).toEqual(['DeclareFun']);
    });

    it('resolves :named terms as global constants after the command', async () => {
        const result = await check('(declare-const p Bool)(assert (! p :named a1))(check-sat-assuming (a1))');
        expect(result.errors).toEqual([]);
    });
});
