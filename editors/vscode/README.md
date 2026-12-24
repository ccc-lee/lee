# Lee for VS Code

Highlighting for `.lee` files, and, from `lee lsp`: errors as you save,
types and goals on hover, go to definition, and completion.

Needs the `lee` command (`cargo install lee`); set `lee.path` if it is
not on `PATH`.

## Build and install

```sh
cd editors/vscode
npm install
npx vsce package          # lee-0.1.0.vsix
code --install-extension lee-0.1.0.vsix
```
