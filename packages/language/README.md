# smt-language

The SMT-LIB 2.7 (+ Z3) language implementation: grammar, builtin theory catalog, scoping, sort checking, validation and LSP services. It has no Node.js dependencies and runs in the browser as well.

```ts
import { createSmtServices } from 'smt-language';
const { shared, Smt } = createSmtServices({ connection, ...fileSystem });
```

See the [repository README](../../README.md) for features and architecture.

- [src/smt.langium](src/smt.langium) – grammar
- [src/builtins](src/builtins) – theory sorts/functions with ranks and docs, commands, options, logics
- [src/scoping](src/scoping) – symbol table (declaration order, push/pop), scope provider, linker
- [src/typing](src/typing) – sorts, rank notation, unification, sort checker
- [src/validation](src/validation) – validation checks
- [src/lsp](src/lsp) – completion, hover, signature help, formatting, rename, code actions, semantic tokens, symbols
- [test](test) – Vitest suites; `npm test`
