import { EmptyFileSystem, type LangiumDocument } from 'langium';
import { parseHelper } from 'langium/test';
import type { Diagnostic } from 'vscode-languageserver';
import { createSmtServices, type Script } from '../src/index.js';

export const { shared, Smt: services } = createSmtServices(EmptyFileSystem);
const parseDocument = parseHelper<Script>(services);

export async function parse(text: string, validation = true): Promise<LangiumDocument<Script>> {
    return parseDocument(text, { validation });
}

export function syntaxErrors(document: LangiumDocument): string[] {
    return [
        ...document.parseResult.lexerErrors.map(e => `lexer: ${e.message}`),
        ...document.parseResult.parserErrors.map(e => `parser: ${e.message}`)
    ];
}

export interface Checked {
    document: LangiumDocument<Script>;
    diagnostics: Diagnostic[];
    errors: string[];
    warnings: string[];
    hints: string[];
}

/** Parses and validates a script and returns its diagnostics grouped by severity. */
export async function check(text: string): Promise<Checked> {
    const document = await parse(text);
    const diagnostics = document.diagnostics ?? [];
    return {
        document,
        diagnostics,
        errors: diagnostics.filter(d => d.severity === 1).map(d => d.message),
        warnings: diagnostics.filter(d => d.severity === 2).map(d => d.message),
        hints: diagnostics.filter(d => d.severity === 4).map(d => d.message),
    };
}

/** Errors of a script that must be valid. */
export async function errorsOf(text: string): Promise<string[]> {
    return (await check(text)).errors;
}
