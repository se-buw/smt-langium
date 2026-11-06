import type { LangiumCoreServices, LangiumDocument } from 'langium';
import { URI } from 'langium';
import chalk from 'chalk';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import type { Diagnostic } from 'vscode-languageserver-types';

/** Recursively collects the files with one of the given extensions below `target` (or `target` itself). */
export async function findFiles(target: string, extensions: readonly string[]): Promise<string[]> {
    const stat = await fs.stat(target);
    if (stat.isFile()) return [path.resolve(target)];
    const result: string[] = [];
    for (const entry of await fs.readdir(target, { withFileTypes: true })) {
        if (entry.name === 'node_modules' || entry.name.startsWith('.')) continue;
        const full = path.join(target, entry.name);
        if (entry.isDirectory()) result.push(...await findFiles(full, extensions));
        else if (extensions.includes(path.extname(entry.name))) result.push(path.resolve(full));
    }
    return result;
}

/** Loads and validates the given files. */
export async function buildDocuments(files: string[], services: LangiumCoreServices): Promise<LangiumDocument[]> {
    const documents = await Promise.all(files.map(f => services.shared.workspace.LangiumDocuments.getOrCreateDocument(URI.file(f))));
    await services.shared.workspace.DocumentBuilder.build(documents, { validation: true });
    return documents;
}

/** Loads and validates a single file, exiting with an error message if it cannot be read. */
export async function extractDocument(fileName: string, services: LangiumCoreServices): Promise<LangiumDocument> {
    const extensions = services.LanguageMetaData.fileExtensions;
    if (!extensions.includes(path.extname(fileName))) {
        console.error(chalk.yellow(`Please choose a file with one of these extensions: ${extensions.join(', ')}.`));
        process.exit(1);
    }
    try {
        await fs.access(fileName);
    } catch {
        console.error(chalk.red(`File ${fileName} does not exist.`));
        process.exit(1);
    }
    const [document] = await buildDocuments([path.resolve(fileName)], services);
    return document;
}

const SEVERITY: Record<number, { label: string; color: (s: string) => string }> = {
    1: { label: 'error', color: chalk.red },
    2: { label: 'warning', color: chalk.yellow },
    3: { label: 'info', color: chalk.blue },
    4: { label: 'hint', color: chalk.gray },
};

/** Prints diagnostics in `file:line:column: severity: message` format. */
export function printDiagnostics(file: string, diagnostics: Diagnostic[]): void {
    const sorted = [...diagnostics].sort((a, b) => a.range.start.line - b.range.start.line || a.range.start.character - b.range.start.character);
    for (const d of sorted) {
        const severity = SEVERITY[d.severity ?? 1];
        const location = `${file}:${d.range.start.line + 1}:${d.range.start.character + 1}`;
        console.log(`${chalk.bold(location)}: ${severity.color(severity.label)}: ${d.message}`);
    }
}
