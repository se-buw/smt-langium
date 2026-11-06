import { describe, expect, it } from 'vitest';
import * as fs from 'node:fs';
import * as path from 'node:path';
import { URI } from 'langium';
import { fileURLToPath } from 'node:url';
import { check, services, shared } from './helpers.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const fixtures = path.join(here, 'fixtures');

describe('example scripts', () => {
    for (const file of fs.readdirSync(fixtures).filter(f => f.endsWith('.smt2'))) {
        it(`${file} has no errors or warnings`, async () => {
            const result = await check(fs.readFileSync(path.join(fixtures, file), 'utf8'));
            const problems = result.diagnostics.filter(d => d.severity! <= 2).map(d => `${d.range.start.line + 1}: ${d.message}`);
            expect(problems).toEqual([]);
        });
    }
});

/**
 * Regression test against the SMT-LIB files of the Z3 repository (benchmarks and examples
 * Z3 accepts). Runs only when the Z3 sources are available in resources/z3-master.
 */
const z3Root = path.resolve(here, '../../../resources/z3-master');
const z3Files = fs.existsSync(z3Root) ? findSmt2(z3Root) : [];

describe.skipIf(z3Files.length === 0)('Z3 corpus', () => {
    it(`produces no errors on ${z3Files.length} Z3 scripts`, async () => {
        const failures: string[] = [];
        for (const [i, file] of z3Files.entries()) {
            const uri = URI.file(`/corpus/script-${i}.smt2`);
            const document = shared.workspace.LangiumDocumentFactory.fromString(fs.readFileSync(file, 'utf8'), uri);
            shared.workspace.LangiumDocuments.addDocument(document);
            await shared.workspace.DocumentBuilder.build([document], { validation: true });
            const errors = (document.diagnostics ?? []).filter(d => d.severity === 1);
            if (errors.length > 0) failures.push(`${path.relative(z3Root, file)}:${errors[0].range.start.line + 1}: ${errors[0].message}`);
            await shared.workspace.DocumentBuilder.update([], [uri]);
        }
        expect(failures).toEqual([]);
        expect(services).toBeDefined();
    }, 300_000);
});

function findSmt2(dir: string, out: string[] = []): string[] {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
        const p = path.join(dir, entry.name);
        if (entry.isDirectory()) findSmt2(p, out);
        else if (entry.name.endsWith('.smt2')) out.push(p);
    }
    return out;
}
