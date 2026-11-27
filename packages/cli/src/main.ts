import type { AstNode } from 'langium';
import { createSmtServices, SmtLanguageMetaData, type Script } from '@se-buw/smt-language';
import chalk from 'chalk';
import { Command } from 'commander';
import { NodeFileSystem } from 'langium/node';
import * as url from 'node:url';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import { buildDocuments, extractDocument, findFiles, printDiagnostics } from './util.js';

const __dirname = url.fileURLToPath(new URL('.', import.meta.url));
const packagePath = path.resolve(__dirname, '..', 'package.json');
const packageContent = await fs.readFile(packagePath, 'utf-8');

export interface ValidateOptions {
    warnings: boolean;
    hints: boolean;
    quiet: boolean;
}

/**
 * Validates SMT-LIB files and directories. Exits with code 1 if any file has errors.
 */
export const validateAction = async (paths: string[], options: ValidateOptions): Promise<void> => {
    const services = createSmtServices(NodeFileSystem).Smt;
    const extensions = SmtLanguageMetaData.fileExtensions;
    const files: string[] = [];
    for (const p of paths.length > 0 ? paths : ['.']) {
        try {
            files.push(...await findFiles(p, extensions));
        } catch (error) {
            console.error(chalk.red(`Cannot read '${p}': ${(error as Error).message}`));
            process.exit(2);
        }
    }
    const unique = [...new Set(files)];
    if (unique.length === 0) {
        console.warn(chalk.yellow(`No ${extensions.join('/')} files found.`));
        return;
    }
    const documents = await buildDocuments(unique, services);
    let errors = 0;
    let warnings = 0;
    let failedFiles = 0;
    for (const document of documents) {
        const diagnostics = (document.diagnostics ?? []).filter(d =>
            d.severity === 1 || (d.severity === 2 && options.warnings) || (d.severity !== undefined && d.severity >= 3 && options.hints));
        const fileErrors = diagnostics.filter(d => d.severity === 1).length;
        errors += fileErrors;
        warnings += diagnostics.filter(d => d.severity === 2).length;
        if (fileErrors > 0) failedFiles++;
        const relative = path.relative(process.cwd(), document.uri.fsPath);
        printDiagnostics(relative.startsWith('..') ? document.uri.fsPath : relative, diagnostics);
    }
    if (!options.quiet) {
        const summary = `${documents.length} file(s) checked: ${errors} error(s), ${warnings} warning(s)`;
        console.log(errors > 0 ? chalk.red.bold(`✖ ${summary} in ${failedFiles} file(s).`) : chalk.green.bold(`✔ ${summary}.`));
    }
    if (errors > 0) process.exit(1);
};

/**
 * Prints the commands of a script with their declared names, or the full AST as JSON.
 */
export const astAction = async (fileName: string, options: { json: boolean }): Promise<void> => {
    const services = createSmtServices(NodeFileSystem).Smt;
    const document = await extractDocument(fileName, services);
    const script = document.parseResult.value as Script;
    if (options.json) {
        console.log(services.serializer.JsonSerializer.serialize(script, { space: 2 }));
        return;
    }
    for (const command of script.commands) {
        const line = document.textDocument.positionAt(command.$cstNode?.offset ?? 0).line + 1;
        const names = declaredNames(command);
        console.log(`${chalk.gray(String(line).padStart(5))}  ${chalk.cyan(command.$type)}${names.length > 0 ? ' ' + names.join(', ') : ''}`);
    }
    const errors = (document.diagnostics ?? []).filter(d => d.severity === 1);
    if (errors.length > 0) {
        console.log();
        printDiagnostics(fileName, errors);
    }
};

function declaredNames(command: AstNode): string[] {
    const names: string[] = [];
    const visit = (node: AstNode) => {
        const name = (node as { name?: unknown }).name;
        if (typeof name === 'string' && node.$type !== 'GenericCommand' && node.$type !== 'TermCommand' && node.$type !== 'SimpleCommand') names.push(name);
    };
    visit(command);
    for (const key of ['definition', 'declarations', 'sorts', 'legacyDatatypes']) {
        const value = (command as unknown as Record<string, unknown>)[key];
        for (const child of Array.isArray(value) ? value : value ? [value] : []) visit(child as AstNode);
    }
    return names;
}

export default function (): void {
    const program = new Command();
    program
        .name('smt-cli')
        .description('Command line tools for SMT-LIB 2.7 scripts (with Z3 extensions)')
        .version(JSON.parse(packageContent).version);

    program
        .command('validate')
        .alias('check')
        .argument('[paths...]', `files or directories to check (extensions: ${SmtLanguageMetaData.fileExtensions.join(', ')})`)
        .option('--no-warnings', 'do not report warnings')
        .option('--hints', 'also report hints (e.g. unused declarations)', false)
        .option('-q, --quiet', 'do not print a summary', false)
        .description('parse, resolve and sort-check SMT-LIB scripts and report problems; exits with code 1 on errors')
        .action(validateAction);

    program
        .command('ast')
        .argument('<file>', 'SMT-LIB file')
        .option('--json', 'print the full abstract syntax tree as JSON', false)
        .description('print the commands of a script and the symbols they declare')
        .action(astAction);

    program.parse(process.argv);
}
