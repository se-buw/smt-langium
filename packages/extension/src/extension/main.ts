import type { LanguageClientOptions, ServerOptions } from 'vscode-languageclient/node.js';
import * as vscode from 'vscode';
import * as path from 'node:path';
import { LanguageClient, TransportKind } from 'vscode-languageclient/node.js';

let client: LanguageClient | undefined;

export async function activate(context: vscode.ExtensionContext): Promise<void> {
    client = await startLanguageClient(context);

    const restartServerCommand = vscode.commands.registerCommand('smt.restartServer', async () => {
        await client?.stop();
        client = await startLanguageClient(context);
        vscode.window.showInformationMessage('SMT-LIB language server restarted.');
    });

    context.subscriptions.push(restartServerCommand);
}

export async function deactivate(): Promise<void> {
    await client?.stop();
    client = undefined;
}

async function startLanguageClient(context: vscode.ExtensionContext): Promise<LanguageClient> {
    const serverModule = context.asAbsolutePath(path.join('out', 'language', 'main.cjs'));
    // --inspect=6009: runs the server in Node's Inspector mode so VS Code can attach for debugging.
    // Set `DEBUG_BREAK` to wait until a debugger is attached.
    const debugOptions = {
        execArgv: ['--nolazy', `--inspect${process.env.DEBUG_BREAK ? '-brk' : ''}=${process.env.DEBUG_SOCKET || '6009'}`]
    };

    const serverOptions: ServerOptions = {
        run: { module: serverModule, transport: TransportKind.ipc },
        debug: { module: serverModule, transport: TransportKind.ipc, options: debugOptions }
    };

    const clientOptions: LanguageClientOptions = {
        documentSelector: [{ scheme: '*', language: 'smt' }]
    };

    const newClient = new LanguageClient('smt', 'SMT-LIB Language Server', serverOptions, clientOptions);
    await newClient.start();
    return newClient;
}
