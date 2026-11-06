//@ts-check
import * as esbuild from 'esbuild';
import * as fs from 'node:fs';
import * as path from 'node:path';
import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
const watch = process.argv.includes('--watch');
const minify = process.argv.includes('--minify');

const success = watch ? 'Watch build succeeded' : 'Build succeeded';

function getTime() {
    const date = new Date();
    return `[${`${padZeroes(date.getHours())}:${padZeroes(date.getMinutes())}:${padZeroes(date.getSeconds())}`}] `;
}

function padZeroes(i) {
    return i.toString().padStart(2, '0');
}

function copyZ3RuntimeAssets() {
    const z3BuildDir = path.dirname(require.resolve('z3-solver/build/z3-built.js'));
    const outExtensionDir = path.resolve('out', 'extension');
    fs.mkdirSync(outExtensionDir, { recursive: true });
    for (const file of ['z3-built.js', 'z3-built.wasm']) {
        fs.copyFileSync(path.join(z3BuildDir, file), path.join(outExtensionDir, file));
    }
    fs.writeFileSync(path.join(outExtensionDir, 'package.json'), JSON.stringify({ type: 'commonjs' }, null, 2) + '\n');
}

const plugins = [{
    name: 'watch-plugin',
    setup(build) {
        build.onEnd(result => {
            if (result.errors.length === 0) {
                copyZ3RuntimeAssets();
                console.log(getTime() + success);
            }
        });
    },
}];

const ctx = await esbuild.context({
    // Entry points for the vscode extension, the Z3 runner and the language server
    entryPoints: ['src/extension/main.ts', 'src/extension/smt-runner.ts', 'src/language/main.ts'],
    outdir: 'out',
    bundle: true,
    target: "ES2017",
    // VSCode's extension host is still using cjs, so we need to transform the code
    format: 'cjs',
    // To prevent confusing node, we explicitly use the `.cjs` extension
    outExtension: {
        '.js': '.cjs'
    },
    loader: { '.ts': 'ts' },
    external: ['vscode', './z3-built'],
    platform: 'node',
    sourcemap: !minify,
    minify,
    plugins
});

if (watch) {
    await ctx.watch();
} else {
    await ctx.rebuild();
    ctx.dispose();
}
