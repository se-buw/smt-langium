import { describe, expect, it } from 'vitest';
import type { LangiumDocument } from 'langium';
import type { CompletionItem, Diagnostic, MarkupContent, Position } from 'vscode-languageserver';
import { parse, services } from './helpers.js';

/** Splits `text` at the cursor marker `|` (use `||` for a literal bar) and parses the rest. */
async function withCursor(text: string): Promise<{ document: LangiumDocument; position: Position }> {
    const marker = text.indexOf('$');
    const source = text.slice(0, marker) + text.slice(marker + 1);
    const document = await parse(source);
    return { document, position: document.textDocument.positionAt(marker) };
}

async function hover(text: string): Promise<string | undefined> {
    const { document, position } = await withCursor(text);
    const result = await services.lsp.HoverProvider!.getHoverContent(document, { textDocument: { uri: document.uri.toString() }, position });
    return (result?.contents as MarkupContent | undefined)?.value;
}

async function complete(text: string): Promise<CompletionItem[]> {
    const { document, position } = await withCursor(text);
    const list = await services.lsp.CompletionProvider!.getCompletion(document, { textDocument: { uri: document.uri.toString() }, position });
    return list?.items ?? [];
}

const labels = (items: CompletionItem[]) => items.map(i => i.label);

describe('hover', () => {
    it('shows signature and documentation of builtins', async () => {
        const content = await hover('(declare-const x (_ BitVec 8))(assert (= (bv$add x x) x))');
        expect(content).toContain('(bvadd (_ BitVec m) (_ BitVec m)+) : (_ BitVec m)');
        expect(content).toContain('FixedSizeBitVectors');
    });

    it('shows user declarations with their leading comment', async () => {
        const content = await hover('; The number of apples.\n(declare-fun apples (Int) Int)\n(assert (> (app$les 1) 0))');
        expect(content).toContain('(declare-fun apples (Int) Int)');
        expect(content).toContain('The number of apples.');
    });

    it('shows the sort of let variables and literals', async () => {
        expect(await hover('(assert (let ((x (+ 1 2.5))) (> x$ 0)))')).toContain('let x : Real');
        expect(await hover('(assert (= #x0$F #x00))')).toContain('#x0F : (_ BitVec 8)');
    });

    it('documents commands, options and logics', async () => {
        expect(await hover('(check-s$at)')).toContain('Checks whether the conjunction');
        expect(await hover('(set-option :produce-mo$dels true)')).toContain('Enables `get-model`');
        expect(await hover('(set-option :smt.mb$qi false)')).toContain('model based quantifier instantiation');
        expect(await hover('(set-logic QF_$BV)')).toContain('bit-vectors');
    });

    it('describes datatypes and constructors', async () => {
        const text = '(declare-datatype Opt ((none) (some (val Int))))(declare-const o O$pt)';
        expect(await hover(text)).toContain('Constructors: `none`, `some`');
        expect(await hover('(declare-datatype Opt ((none) (some (val Int))))(assert (is-so$me none))')).toContain('constructor some (val Int) : Opt');
    });
});

describe('completion', () => {
    it('offers command templates at the top level', async () => {
        const items = await complete('(declare-const x Int)\n$');
        expect(labels(items)).toContain('(assert)');
        expect(items.find(i => i.label === '(declare-fun)')?.textEdit?.newText).toBe('(declare-fun ${1:f} (${2:Int}) ${3:Int})');
    });

    it('offers command keywords after an opening parenthesis', async () => {
        expect(labels(await complete('($'))).toEqual(expect.arrayContaining(['assert', 'check-sat', 'declare-fun', 'set-option']));
    });

    it('offers symbols in scope, locals first', async () => {
        const items = await complete('(declare-const apple Int)(assert (forall ((avocado Int)) (> a$ 0)))');
        const names = labels(items);
        expect(names).toEqual(expect.arrayContaining(['apple', 'avocado', 'and', 'abs']));
        const sorted = [...items].sort((a, b) => (a.sortText ?? '').localeCompare(b.sortText ?? ''));
        expect(sorted[0].label).toBe('avocado');
    });

    it('works while typing (unbalanced parentheses)', async () => {
        expect(labels(await complete('(declare-const apple Int)\n(assert (> a$'))).toContain('apple');
        expect(labels(await complete('(declare-const apple Int)\n(assert (forall ((avocado Int)) (> av$'))).toContain('avocado');
        expect(labels(await complete('(declare-datatype Opt ((none) (some (val Int))))\n(declare-const o Opt)\n(assert (= (va$'))).toContain('val');
    });

    it('does not offer symbols declared later', async () => {
        expect(labels(await complete('(assert (> zeb$ 0))(declare-const zebra Int)'))).not.toContain('zebra');
    });

    it('offers sorts in sort positions', async () => {
        expect(labels(await complete('(declare-sort Color 0)(declare-const c Co$)'))).toEqual(expect.arrayContaining(['Color']));
    });

    it('offers options, option values, info flags and logics', async () => {
        expect(labels(await complete('(set-option :produce-$'))).toEqual(expect.arrayContaining([':produce-models', ':produce-unsat-cores']));
        expect(labels(await complete('(set-option :produce-models $'))).toEqual(['true', 'false']);
        expect(labels(await complete('(get-info :$'))).toContain(':reason-unknown');
        expect(labels(await complete('(set-logic QF_$'))).toContain('QF_BV');
        expect(labels(await complete('(assert (! true :$'))).toContain(':named');
    });
});

describe('signature help', () => {
    async function signatureHelp(text: string) {
        const { document, position } = await withCursor(text);
        return services.lsp.SignatureHelp!.provideSignatureHelp(document, { textDocument: { uri: document.uri.toString() }, position });
    }

    it('shows the ranks of a builtin and the active argument', async () => {
        const help = await signatureHelp('(declare-const x (_ BitVec 8))(assert (= (bvadd x $');
        expect(help?.signatures[0].label).toBe('(bvadd (_ BitVec m) (_ BitVec m)+) : (_ BitVec m)');
        expect(help?.activeParameter).toBe(1);
    });

    it('shows user function signatures', async () => {
        const help = await signatureHelp('(declare-fun f (Int Bool) Real)(assert (> (f $');
        expect(help?.signatures[0].label).toBe('(f Int Bool) : Real');
        expect(help?.activeParameter).toBe(0);
    });

    it('shows command syntax', async () => {
        const help = await signatureHelp('(declare-fun $');
        expect(help?.signatures[0].label).toBe('(declare-fun ⟨symbol⟩ (⟨sort⟩*) ⟨sort⟩)');
    });
});

describe('formatting', () => {
    async function format(text: string): Promise<string> {
        const document = await parse(text);
        const edits = await services.lsp.Formatter!.formatDocument(document, { textDocument: { uri: document.uri.toString() }, options: { tabSize: 2, insertSpaces: true } });
        const lines = text.split('\n');
        for (const edit of [...edits].reverse()) {
            lines[edit.range.start.line] = edit.newText;
        }
        return lines.join('\n');
    }

    it('indents by parenthesis depth and trims trailing whitespace', async () => {
        expect(await format('(assert\n(and   \n      (> x 0)\n(< x 10)))')).toBe('(assert\n  (and\n    (> x 0)\n    (< x 10)))');
    });

    it('leaves multi-line strings and quoted symbols alone', async () => {
        const text = '(set-info :source |first\n   second|)\n(echo "a\n   b")';
        expect(await format(text)).toBe(text);
    });

    it('dedents lines starting with closing parentheses', async () => {
        expect(await format('(assert\n    (and true\n      )\n   )')).toBe('(assert\n  (and true\n  )\n)');
    });
});

describe('navigation and refactoring', () => {
    it('goes to the declaration of user symbols but not of builtins', async () => {
        const { document, position } = await withCursor('(declare-const apples Int)\n(assert (> app$les 0))');
        const links = await services.lsp.DefinitionProvider!.getDefinition(document, { textDocument: { uri: document.uri.toString() }, position });
        expect(links?.[0].targetSelectionRange.start).toEqual({ line: 0, character: 15 });
        const builtin = await withCursor('(assert (and$ true))');
        const none = await services.lsp.DefinitionProvider!.getDefinition(builtin.document, { textDocument: { uri: builtin.document.uri.toString() }, position: builtin.position });
        expect(none ?? []).toEqual([]);
    });

    it('renames symbols including testers and refuses builtins', async () => {
        const { document, position } = await withCursor('(declare-datatype O ((no$ne) (some (v Int))))(assert (is-none none))(assert ((_ is some) none))');
        const edit = await services.lsp.RenameProvider!.rename(document, { textDocument: { uri: document.uri.toString() }, position, newName: 'empty' });
        const texts = Object.values(edit?.changes ?? {})[0].map(e => e.newText).sort();
        expect(texts).toEqual(['empty', 'empty', 'empty', 'is-empty']);
        const builtin = await withCursor('(assert (an$d true))');
        expect(await services.lsp.RenameProvider!.prepareRename(builtin.document, { textDocument: { uri: builtin.document.uri.toString() }, position: builtin.position })).toBeUndefined();
    });

    it('finds references and highlights them', async () => {
        const { document, position } = await withCursor('(declare-const a$pples Int)\n(assert (> apples 0))\n(assert (< apples 9))');
        const refs = await services.lsp.ReferencesProvider!.findReferences(document, { textDocument: { uri: document.uri.toString() }, position, context: { includeDeclaration: true } });
        expect(refs.map(r => r.range.start.line)).toEqual([0, 1, 2]);
        const highlights = await services.lsp.DocumentHighlightProvider!.getDocumentHighlight(document, { textDocument: { uri: document.uri.toString() }, position });
        expect(highlights?.length).toBe(3);
    });

    it('lists declarations as document symbols', async () => {
        const document = await parse('(declare-const x Int)(declare-datatype Opt ((none) (some (val Int))))(define-fun f ((a Int)) Int a)');
        const symbols = await services.lsp.DocumentSymbolProvider!.getSymbols(document, { textDocument: { uri: document.uri.toString() } });
        expect(symbols.map(s => s.name)).toEqual(['x', 'Opt', 'f']);
        expect(symbols[1].children?.map(c => c.name)).toEqual(['none', 'some']);
        expect(symbols[1].children?.[1].children?.map(c => c.name)).toEqual(['val']);
    });
});

describe('code actions', () => {
    async function actions(text: string) {
        const document = await parse(text);
        const diagnostics = document.diagnostics as Diagnostic[];
        const result = await services.lsp.CodeActionProvider!.getCodeActions(document, {
            textDocument: { uri: document.uri.toString() }, range: diagnostics[0].range, context: { diagnostics }
        });
        return (result ?? []).map(a => ('edit' in a ? { title: a.title, text: Object.values(a.edit?.changes ?? {})[0][0].newText } : { title: a.title, text: '' }));
    }

    it('offers did-you-mean replacements', async () => {
        expect(await actions('(declare-const counter Int)(assert (> countr 0))')).toContainEqual({ title: "Replace with 'counter'", text: 'counter' });
        expect(await actions('(chek-sat)')).toContainEqual({ title: "Replace with 'check-sat'", text: 'check-sat' });
    });

    it('offers declarations for unknown symbols', async () => {
        expect(await actions('(assert (> unknownThing 0))')).toContainEqual({ title: "Declare constant 'unknownThing'", text: '(declare-const unknownThing Int)\n' });
        expect(await actions('(assert (> (g 1 2) 0))')).toContainEqual({ title: "Declare function 'g'", text: '(declare-fun g (Int Int) Int)\n' });
        expect(await actions('(assert flag)')).toContainEqual({ title: "Declare constant 'flag'", text: '(declare-const flag Bool)\n' });
        expect(await actions('(declare-const c Colour)')).toContainEqual({ title: "Declare sort 'Colour'", text: '(declare-sort Colour 0)\n' });
    });
});

describe('semantic tokens', () => {
    it('classifies builtins, user functions, variables and sorts', async () => {
        const document = await parse('(declare-fun f (Int) Int)(assert (forall ((x Int)) (> (f x) 0)))');
        const tokens = await services.lsp.SemanticTokenProvider!.semanticHighlight(document, { textDocument: { uri: document.uri.toString() } });
        expect(tokens.data.length).toBeGreaterThan(0);
        expect(tokens.data.length % 5).toBe(0);
    });
});
