# lee-check

Independent checker for Lee's .core files, depending on the Lee kernel alone.

獨立檢查器：只依賴 kernel（`lee-core`），重新檢查 `lee dump --core` 輸出的 `.core` 檔，不需要信任 elaborator。

這是 [Lee](https://github.com/ccc-lee/lee) 的一部分：一個語法像 Lean 4 的依賴型別函數式語言。一般使用者請安裝命令列工具：

```sh
cargo install lee
```

授權與原始碼：<https://github.com/ccc-lee/lee>
