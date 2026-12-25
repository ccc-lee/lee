# Lee for VS Code

Highlighting for `.lee` files, and, from `lee lsp`: errors as you save,
types and goals on hover, go to definition, and completion.

Needs the `lee` command (`cargo install lee`); set `lee.path` if it is
not on `PATH`.

## Build and install

```sh
cd editors/vscode
npm install
npx vsce package
code --install-extension lee-0.1.0.vsix
```

`vsce package` writes `lee-0.1.0.vsix`. If `code` is not found, run
**Shell Command: Install 'code' command in PATH** from VS Code's command
palette, or use
`"/Applications/Visual Studio Code.app/Contents/Resources/app/bin/code"`.
`node_modules/` and the `.vsix` are ignored by git.
