# smt-cli

Command line tools for SMT-LIB 2.7 scripts (with Z3 extensions).

```bash
smt-cli validate [paths...]       # check files/directories; exit code 1 on errors
    --no-warnings                 # report errors only
    --hints                       # also report hints (unused declarations)
    -q, --quiet                   # no summary line
smt-cli ast <file> [--json]       # list commands and declared symbols, or dump the AST
```

From the repository root: `node packages/cli/bin/cli.js validate <paths...>`.
