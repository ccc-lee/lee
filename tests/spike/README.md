# 與 Spike 比對

`compare.py` 把一支 RISC-V 組合語言程式同時跑在 Spike 與 Rue 的 RV64 模型（`Models.Rv64`）上，比對程式寫到的每個暫存器。

```sh
cargo build
python3 tests/spike/compare.py tests/spike/alu.S
```

需要 `riscv64-unknown-elf-gcc` 與 `spike`（不在 `cargo test` 裡）。程式要與位置無關：模型從 0 開始跑，Spike 從 `0x80000000`；存放位址的暫存器列在 `# addr:` 註解裡，兩邊應剛好差 `0x80000000`。程式最後寫 `tohost` 讓 Spike 停下，模型則在最後的迴圈裡用完步數。
