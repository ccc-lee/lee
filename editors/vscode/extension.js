// Starts `lee lsp` for .lee files.
const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

function activate(context) {
  const command = vscode.workspace.getConfiguration("lee").get("path") || "lee";
  const server = { command, args: ["lsp"] };
  client = new LanguageClient(
    "lee",
    "Lee",
    { run: server, debug: server },
    { documentSelector: [{ scheme: "file", language: "lee" }] }
  );
  client.start();
  context.subscriptions.push({ dispose: () => client && client.stop() });
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
