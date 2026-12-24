# 與 Spike 比對

`compare.py` 把一支 RISC-V 組合語言程式同時跑在 Spike 與 Lee 的 RV64 模型（`Models.Rv64`）上，比對程式寫到的每個暫存器。

```sh
cargo build
python3 tests/spike/compare.py tests/spike/alu.S
```

需要 `riscv64-unknown-elf-gcc` 與 `spike`。`cargo test` 的 `spike_agrees`（`crates/leec/tests/spike.rs`）會跑這個目錄下所有 `.S`；找不到這些工具時略過。程式要與位置無關：模型從 0 開始跑，Spike 從 `0x80000000`；存放位址的暫存器列在 `# addr:` 註解裡，兩邊應剛好差 `0x80000000`。程式最後寫 `tohost` 讓 Spike 停下，模型則在最後的迴圈裡用完步數。

`# entry: kernel` 讓模型從該符號開始（監督者模式）；Spike 仍從頭在機器模式執行，前導程式開放 PMP、委派 trap 後 `mret` 到同一個符號。`smode.S` 在執行時依 `pc` 建 Sv39 頁表（恆等映射的 1 GiB 頁，加上高 1 GiB、有 U 位元的別名），`sret` 到使用者程式，使用者 `ecall` 回到核心的 handler。
