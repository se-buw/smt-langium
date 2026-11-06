# Z3 & SMT-LIB Extension for Visual Studio Code

## Features

- **SMT-LIB 2.7 + Z3 Language Server (LSP)**:
  - Syntax and semantic diagnostics, sort checking, and unused declaration hints
  - Context-aware code completion for commands, options, logics, builtins, and user declarations
  - Hover documentation and signature help for SMT-LIB 2.7 and Z3 theories
  - Go to Definition, Find References, Rename Symbol, Document Symbols, and Formatting
  - Rich semantic and TextMate syntax highlighting for `.smt2` files
- **Execute SMT-LIB2 files with Z3** directly in VS Code (via WebAssembly, without needing a separate Z3 installation)

> [!TIP]
> To use the Z3 solver online, check out the [FM Playground](https://play.formal-methods.net/?check=SMT)!

![](images/smt-z3-features.gif)

## Usage

For executing SMT-LIB2 files, open a `.smt2` file and click on the `▶ Execute` CodeLens button at the top of the editor (or on the current line). The result will be displayed in the **Z3 Output** panel. You can also open the Command Palette (`Ctrl+Shift+P` / `⌘+⇧+P`) and run `SMT-Z3: Execute Z3`.

To stop a running execution, click on the `⏹ Stop` button or run `SMT-Z3: Stop Z3`.

To restart the language server at any time, run `SMT-Z3: Restart Language Server`.

### Configuration

Open the settings (`Ctrl+Shift+P` or `⌘+⇧+P`) and search for `SMT-Z3: Open Settings`:

- **Enable the experimental SMT-LIB / Z3 Language Server** (`smt-z3.enableLsp`):
  Enables or disables the language server (default: `true`).
- **Show Execute/Stop CodeLens button on the current line** (`smt-z3.showCurrentLineCodeLens`):
  Shows `▶ Execute | ⏹ Stop` on the active line of the editor.
- **Show the timestamp of the last solve operation and the time taken** (`smt-z3.showSolveTime`):
  Displays the timestamp and execution duration in the Z3 Output window.
- **Timeout in milliseconds for SMT-Z3 execution** (`smt-z3.timeout`):
  Sets the timeout in milliseconds for Z3 execution (default: `60000` ms).

## License

This extension is licensed under the MIT License. See [LICENSE](LICENSE) for more information.

For Z3 itself, see the [Z3 License](https://github.com/Z3Prover/z3/blob/master/LICENSE.txt).
