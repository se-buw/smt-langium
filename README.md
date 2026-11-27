<div align="center">
  <h1>SMT-Langium</h1>
  <p>A <a href="https://langium.org/">Langium</a>-based Language Server, library, and CLI for SMT-LIB 2.7 scripts with Z3 extensions.</p>

  <p>
    <a href="https://www.npmjs.com/package/@se-buw/smt-language"><img src="https://img.shields.io/npm/v/@se-buw/smt-language" alt="npm version"></a>
    <a href="https://play.formal-methods.net/"><img src="https://img.shields.io/website?url=https%3A%2F%2Fplay.formal-methods.net%2F&label=FM%20Playground" alt="FM Playground"></a>
    <a href="https://github.com/se-buw/smt-langium/issues"><img src="https://img.shields.io/github/issues/se-buw/smt-langium" alt="GitHub issues"></a>
    <img src="https://img.shields.io/github/license/se-buw/smt-langium" alt="License">
  </p>
</div>

Powers SMT-LIB language support in [FM Playground](https://play.formal-methods.net/) (browser) and the [SMT Z3 VS Code extension](https://github.com/soaibsafi/smt-z3-vscode).

## Features

- **SMT-LIB 2.7 & Z3 grammar** with error recovery and full builtin theory catalogs (Core, Ints/Reals, Arrays, BitVec, FloatingPoint, Strings/RegEx, HO-Core, and Z3 extensions).
- **Diagnostics**: scope-aware name resolution (`push`/`pop`, `reset`, local binders), sort checking, option/logic validation, and unused declaration hints.
- **LSP editor features**: completion, hover, signature help, go to definition, find references, document symbols, rename, quick fixes, semantic highlighting, and formatting.
- **Zero Node.js dependencies** in `@se-buw/smt-language` — runs in both Node.js and browsers.

## Usage

### Library / Language Server (`@se-buw/smt-language`)

```bash
npm install @se-buw/smt-language langium vscode-languageserver
```

```ts
import { EmptyFileSystem } from 'langium';
import { startLanguageServer } from 'langium/lsp';
import { createConnection } from 'vscode-languageserver/browser.js';
import { createSmtServices } from '@se-buw/smt-language';

const connection = createConnection(/* reader, writer */);
const { shared } = createSmtServices({ connection, ...EmptyFileSystem });
startLanguageServer(shared);
```

Language ID is `smt` (`.smt2`). The TextMate grammar is exported at `@se-buw/smt-language/syntaxes/smt.tmLanguage.json`.

### CLI

```bash
node packages/cli/bin/cli.js validate examples/ file.smt2
node packages/cli/bin/cli.js ast file.smt2
```

## Packages

| Package | Description |
| :--- | :--- |
| [`packages/language`](packages/language) | Core grammar, builtins, scoping, sort checker, validation, and LSP (`@se-buw/smt-language`). |
| [`packages/cli`](packages/cli) | CLI for validating scripts and inspecting ASTs (`smt-cli`). |
| [`packages/extension`](packages/extension) | Private VS Code dev harness (`F5`) for testing the LSP locally. |

## Development

Requires **Node.js ≥ 20.10.0** and **npm ≥ 10.2.3**.

```bash
npm install
npm run langium:generate
npm run build
npm test
```

## License

[MIT](LICENSE)
