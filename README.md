<div align="center">
  <!-- <img src="./frontend/public/logo_se.png" width="100px" /> -->
  <h1>A Language Server and Tooling for SMT-LIB 2</h1>
  <p>A <a href="https://langium.org/">Langium</a>-based language server, VS Code extension and CLI for SMT-LIB 2.7 scripts with Z3 extensions.</p>

  <p>The LSP is integrated into <a href="https://play.formal-methods.net/">FM Playground</a> demonstrating the language features in a browser environment.</p>
  <a href="https://play.formal-methods.net/"><img src="https://img.shields.io/website?url=https%3A%2F%2Fplay.formal-methods.net%2F&label=play.formal-methods.net" alt="FM Playground"></a>
  <img src="https://img.shields.io/github/issues/se-buw/smt-langium" alt="GitHub issues">
  <img src="https://img.shields.io/github/license/se-buw/smt-langium" alt="GitHub License">
  <hr>
</div>

## Features

**Language coverage**

- The complete concrete syntax of SMT-LIB 2.7 (Appendix B of the standard):
  - all commands, including `define-const` and `declare-sort-parameter`;
  - `lambda` and the `@` application operator;
  - `match` with the `_` wildcard;
  - `check-sat-assuming` over arbitrary terms;
  - quoted symbols `|...|`, `""` string escapes, indexed and qualified identifiers, attributes and s-expressions.
- Z3 extensions:
  - optimization (`maximize`, `minimize`, `assert-soft`, `get-objectives`);
  - tactics (`check-sat-using`, `apply`), `eval`, `simplify`;
  - fixedpoint (`declare-rel`, `declare-var`, `rule`, `query`), `get-consequences`, `set-initial-value`, `declare-type-var`;
  - legacy `declare-datatypes` syntax, `#| ... |#` comments, negative numerals, `:pattern (f x)`;
  - all other Z3 commands as generic commands.
- A builtin library of every theory sort and function of SMT-LIB and Z3, with signatures and documentation. It covers Core, Ints/Reals, ArraysEx, bit-vectors, floating point, strings and regular expressions, HO-Core, plus Z3's sequences, sets, characters, pseudo-Booleans, special relations, finite fields and finite sets. See [builtins/](packages/language/src/builtins).

**Diagnostics**

- **Syntax errors** with recovery.
- **Name resolution that follows SMT-LIB's execution model:**
  - symbols must be declared before use;
  - `push`/`pop`, `reset`, `reset-assertions` and `:global-declarations` control visibility;
  - local binders (`let`, quantifiers, `lambda`, `match`, `par`, `define-sort`) shadow globals;
  - sorts and functions have separate namespaces.
  - Messages explain *why* a symbol is unknown (used before declaration, removed by `pop`, or a likely typo) and suggest a fix.
- **Sort checking:** argument and result sorts of all builtin and user functions, including:
  - bit-vector widths (`concat`, `extract`, `zero_extend`, …);
  - polymorphic datatypes and arrays;
  - Z3's Int→Real coercion and function overloading.
- **Validation:**
  - unknown commands, options and logics;
  - option value types and `set-info` values;
  - duplicate declarations, and redeclared theory symbols;
  - sort arity and indices;
  - datatype declaration consistency;
  - `set-logic` placement, popping too many levels;
  - non-closed `:named` terms.
  - Unused declarations and variables are shown as hints.

**Editor features**

- **Completion:**
  - command templates and keywords;
  - symbols in scope, with signatures and documentation;
  - sorts;
  - option names and values (including all ~770 Z3 parameters), info flags, logics and term attributes.
- **Hover:**
  - signatures and documentation of builtins, user declarations (including the `;` comments above them), commands and options;
  - the sort of literals and `let` variables.
- **Signature help** for function applications and commands.
- **Navigation:** go to definition, find references, document highlights, outline (datatypes with constructors and selectors).
- **Refactoring:** rename (keeps Z3 testers `is-C` in sync, quotes names when needed).
- **Quick fixes:** "did you mean …" replacements, and declaring an unknown constant, function or sort.
- **Highlighting:**
  - semantic highlighting that distinguishes theory functions, user functions, constants, bound variables, constructors, selectors and sorts;
  - a TextMate grammar for basic highlighting.
- **Formatting:** re-indents by parenthesis depth and never changes line breaks.

**Robustness**

- Machine-generated benchmarks can nest terms thousands of levels deep. Terms nested deeper than 160 levels are skipped with a warning, and the rest of the file is still analysed.
- The 358 `.smt2` files of the Z3 repository produce no errors.

## Prerequisites

| Requirement | Version                                  |
| ----------- | ---------------------------------------- |
| Node.js     | ≥ 20.10.0 (20.19.2 recommended via Volta) |
| npm         | ≥ 10.2.3                                 |

## Installation

```bash
git clone https://github.com/se-buw/smt-langium.git
cd smt-langium
npm install
npm run langium:generate
npm run build
```

## Usage

### VS Code extension (local development)

Open the repository in VS Code and run the **Run Extension** launch configuration (`F5`) to test the language server on `.smt2` files. For the published VS Code extension with Z3 solver integration, see [smt-z3-vscode](https://github.com/soaibsafi/smt-z3-vscode).

### Command line

```bash
# Check files or whole directories; exits with code 1 if there are errors.
node packages/cli/bin/cli.js validate examples/ other.smt2
node packages/cli/bin/cli.js validate --hints --no-warnings file.smt2

# List the commands of a script and the symbols they declare, or dump the AST as JSON.
node packages/cli/bin/cli.js ast file.smt2
node packages/cli/bin/cli.js ast --json file.smt2
```

### Embedding the language server (e.g. in a browser)

The language package has no Node.js dependencies. Create the services with any Langium file system and start the server:

```ts
import { EmptyFileSystem } from 'langium';
import { startLanguageServer } from 'langium/lsp';
import { BrowserMessageReader, BrowserMessageWriter, createConnection } from 'vscode-languageserver/browser.js';
import { createSmtServices } from '@se-buw/smt-language';

const connection = createConnection(new BrowserMessageReader(self), new BrowserMessageWriter(self));
const { shared } = createSmtServices({ connection, ...EmptyFileSystem });
startLanguageServer(shared);
```

The language id is `smt`. Copy `packages/language/syntaxes/smt.tmLanguage.json` for TextMate highlighting. Enable semantic highlighting in the client for the richer symbol colouring.

## Project structure

```
smt-langium/
├── packages/
│   ├── language/                      # Language implementation (published as @se-buw/smt-language)
│   │   ├── src/
│   │   │   ├── smt.langium            # Grammar (source of truth)
│   │   │   ├── smt-module.ts          # Dependency injection: wires all services below
│   │   │   ├── smt-parser.ts          # Parser wrapper: nesting limit, stack-overflow recovery
│   │   │   ├── smt-value-converter.ts # |quoted| symbols, "" escapes
│   │   │   ├── builtins/              # Theory catalogs (sorts, functions, ranks, docs),
│   │   │   │                          # commands, options/logics, generated Z3 parameters
│   │   │   ├── scoping/               # Symbol table (push/pop), scope provider, linker messages
│   │   │   ├── typing/                # Sort model, rank notation, unification, sort checker
│   │   │   ├── validation/            # Validation checks
│   │   │   ├── lsp/                   # Completion, hover, signature help, formatter, rename,
│   │   │   │                          # code actions, semantic tokens, symbols, definition
│   │   │   └── workspace/             # Loads the builtin library document
│   │   ├── scripts/extract-z3-params.mjs  # Regenerates src/builtins/z3-params.ts from Z3 sources
│   │   ├── syntaxes/smt.tmLanguage.json   # Hand-written TextMate grammar
│   │   └── test/                      # Vitest suites and example scripts (test/fixtures)
│   ├── cli/                           # smt-cli: validate, ast
│   └── extension/                     # VS Code extension (client + bundled server)
└── resources/                         # SMT-LIB 2.7 reference and Z3 sources (not committed)
```

### How it works

- **Builtins** are data. Each function has *ranks* written in a small notation, e.g. `bvadd` is `(_ BitVec m) (_ BitVec m)+ -> (_ BitVec m)` and `(_ extract i j)` is `(_ BitVec m) -> (_ BitVec {i-j+1})`; see [builtins/types.ts](packages/language/src/builtins/types.ts). The library materializes the catalog as an in-memory document (`builtin:///smt-lib-builtins.smt2`), so references to theory symbols are ordinary Langium cross-references.
- **Scoping.** The [symbol table](packages/language/src/scoping/symbol-table.ts) records the offset range in which each global declaration is visible, following the assertion stack. The [scope provider](packages/language/src/scoping/smt-scope-provider.ts) combines local binders, visible globals and builtins.
- **Sort checking.** The [sort checker](packages/language/src/typing/sort-checker.ts) infers sorts bottom-up and unifies them against ranks. It is deliberately lenient: unknown sorts match anything, so only definite errors are reported.

## Development

```bash
npm run langium:generate   # after changing src/smt.langium
npm run build              # compile all packages and bundle the extension
npm run watch              # incremental TypeScript build
npm test                   # run the test suite
```

The test suite contains:

- unit tests for parsing, scoping, sort checking, validation and LSP features;
- the example scripts in [test/fixtures](packages/language/test/fixtures);
- a regression run over the Z3 repository's `.smt2` files. This run only happens when the Z3 sources are available in `resources/z3-master`.

To refresh the Z3 parameter list after updating the Z3 sources:

```bash
cd packages/language && node scripts/extract-z3-params.mjs ../../resources/z3-master
```
