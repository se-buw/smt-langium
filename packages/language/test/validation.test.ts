import { describe, expect, it } from 'vitest';
import { check, errorsOf } from './helpers.js';

describe('commands', () => {
    it('reports unknown commands with a suggestion', async () => {
        expect(await errorsOf('(asert true)')).toEqual(["Unknown command 'asert'. Did you mean 'assert'?"]);
        expect(await errorsOf('(frobnicate 1 2)')).toEqual(["Unknown command 'frobnicate'."]);
    });

    it('accepts known Z3 commands without dedicated syntax', async () => {
        expect(await errorsOf('(help)(get-proof-graph)(labels)(include "x.smt2")(reset-preferences)')).toEqual([]);
    });

    it('checks set-logic', async () => {
        expect((await check('(set-logic QF_FOO)')).warnings).toEqual(["Unknown logic 'QF_FOO'."]);
        expect(await errorsOf('(set-logic QF_LIA)(set-logic QF_BV)')).toEqual(['The logic has already been set.']);
        expect(await errorsOf('(declare-const x Int)(set-logic QF_LIA)')).toEqual(["'set-logic' must come before any declaration, definition or assertion."]);
        expect(await errorsOf('(set-option :produce-models true)(set-info :status sat)(set-logic QF_LIA)')).toEqual([]);
    });

    it('checks options', async () => {
        expect((await check('(set-option :produce-modles true)')).warnings).toEqual(["Unknown option ':produce-modles'."]);
        expect(await errorsOf('(set-option :produce-models 1)')).toEqual(["Option ':produce-models' expects true or false."]);
        expect(await errorsOf('(set-option :random-seed true)')).toEqual(["Option ':random-seed' expects a non-negative numeral."]);
        expect(await errorsOf('(set-option :produce-models)')).toEqual(["Option ':produce-models' requires a value."]);
        // Z3 parameters, with '-' and '_' treated alike.
        expect((await check('(set-option :smt.mbqi false)(set-option :smt.random-seed 3)(set-option :timeout 1000)')).diagnostics).toEqual([]);
        expect((await check('(get-option :produce-models)')).diagnostics).toEqual([]);
    });

    it('checks set-info', async () => {
        expect(await errorsOf('(set-info :status maybe)')).toEqual(["':status' must be one of sat, unsat or unknown."]);
        expect(await errorsOf('(set-info :smt-lib-version two)')).toEqual(["':smt-lib-version' must be a version number such as 2.7."]);
        expect(await errorsOf('(set-info :status unsat)(set-info :smt-lib-version 2.7)(set-info :source |x|)(set-info :foo bar)')).toEqual([]);
    });

    it('checks push and pop numerals', async () => {
        expect(await errorsOf('(push -1)')).toEqual(['The number of levels must be a non-negative numeral.']);
    });

    it('checks datatype declarations', async () => {
        expect(await errorsOf('(declare-datatypes ((A 0) (B 0)) (((a))))')).toEqual(['2 datatype sort(s) are declared, but 1 definition(s) are given.']);
        expect(await errorsOf('(declare-datatypes ((L 1)) (((nil) (cons (hd Int)))))'))
            .toEqual(["Datatype 'L' has arity 1 and needs (par (...)) with 1 parameter(s)."]);
        expect(await errorsOf('(declare-datatype C ((red) (red)))')).toContain("Duplicate constructor 'red'.");
    });

    it('checks define-funs-rec', async () => {
        expect(await errorsOf('(define-funs-rec ((f ((x Int)) Int) (g ((x Int)) Int)) ((f x)))')).toContain('2 function(s) are declared, but 1 bodies are given.');
    });
});

describe('declarations', () => {
    it('reports duplicate declarations', async () => {
        expect(await errorsOf('(declare-const x Int)(declare-const x Int)')).toEqual(["Symbol 'x' is already declared."]);
        expect(await errorsOf('(declare-sort S 0)(declare-sort S 0)')).toEqual(["Sort 'S' is already declared."]);
        expect(await errorsOf('(declare-fun f (Int) Int)(define-fun f ((x Int)) Int x)')).toEqual(["Function 'f' is already declared with the same argument sorts."]);
    });

    it('allows Z3 overloading with different argument sorts', async () => {
        expect(await errorsOf('(declare-fun f (Int) Int)(declare-fun f (Bool) Int)(assert (> (f 1) (f true)))')).toEqual([]);
    });

    it('rejects redeclaring standard theory symbols', async () => {
        const plus = await errorsOf('(declare-fun + (Int Int) Int)');
        expect(plus).toHaveLength(1);
        expect(plus[0]).toMatch(/^'\+' is a builtin symbol \(.*\) with the same argument sorts and cannot be redeclared\.$/);
        expect(await errorsOf('(declare-sort Int 0)')).toEqual(["'Int' is a builtin sort and cannot be redeclared."]);
        // Different argument sorts are fine (Z3 overloads).
        expect(await errorsOf('(declare-fun + (Bool Bool) Bool)')).toEqual([]);
    });

    it('only warns about Z3 extras when they are active', async () => {
        expect((await check('(declare-fun union ((Array Int Bool) (Array Int Bool)) (Array Int Bool))')).warnings).toHaveLength(1);
        expect((await check('(set-logic UF)(declare-sort Set 0)')).diagnostics).toEqual([]);
        expect((await check('(declare-sort Set 0)')).warnings).toEqual(["'Set' shadows a Z3 builtin sort (Z3 Arrays & Sets)."]);
    });

    it('requires named terms to be closed', async () => {
        expect(await errorsOf('(assert (forall ((x Int)) (! (> x 0) :named n)))'))
            .toEqual(["Named term 'n' contains the bound variable 'x'; only closed terms can be named."]);
        expect(await errorsOf('(declare-const y Int)(assert (! (> y 0) :named n))')).toEqual([]);
    });

    it('marks unused declarations and variables as hints', async () => {
        const result = await check('(declare-const unused Int)(declare-const used Int)(assert (> used 0))(assert (forall ((q Int)) true))');
        expect(result.hints).toEqual(["'unused' is declared but never used.", "'q' is never used."]);
    });
});

describe('sorts', () => {
    it('checks sort arity', async () => {
        expect(await errorsOf('(declare-const a (Array Int))')).toEqual(["Sort 'Array' expects at least 2 sort argument(s) but got 1."]);
        expect(await errorsOf('(declare-const a Array)')).toEqual(["Sort 'Array' expects at least 2 sort argument(s) but got 0."]);
        expect(await errorsOf('(declare-sort S 1)(declare-const s S)')).toEqual(["Sort 'S' expects 1 sort argument(s) but got 0."]);
        expect(await errorsOf('(declare-const i (Int Int))')).toEqual(["Sort 'Int' expects 0 sort argument(s) but got 1."]);
        expect(await errorsOf('(define-sort P (X Y) (Array X Y))(declare-const p (P Int))')).toEqual(["Sort 'P' expects 2 sort argument(s) but got 1."]);
    });

    it('checks indexed sorts', async () => {
        expect(await errorsOf('(declare-const x BitVec)')).toEqual(["Sort 'BitVec' expects 1 index(es), e.g. (_ BitVec n)."]);
        expect(await errorsOf('(declare-const x (_ BitVec 0))')).toEqual(['The width of a bit-vector sort must be positive.']);
        expect(await errorsOf('(declare-const x (_ Int 3))')).toEqual(["Sort 'Int' is not indexed."]);
        expect(await errorsOf('(declare-const x (_ FloatingPoint 1 24))')).toEqual(['Exponent and significand sizes of a floating-point sort must be greater than 1.']);
        expect(await errorsOf('(declare-const x Float32)(declare-const y (_ FloatingPoint 11 53))')).toEqual([]);
    });
});
