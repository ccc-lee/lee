#!/usr/bin/env python3
"""Run a RISC-V program on Spike and on the Rue model (Models.Rv64) and
compare the registers it writes.

  python3 tests/spike/compare.py tests/spike/alu.S [more.S ...]

Needs riscv64-unknown-elf-gcc and spike on PATH. The program must be
position independent: the model runs it at 0, Spike at 0x80000000, so a
register holding an address must differ by exactly that (list such
registers in a `# addr: x13 x28` comment). `# entry: name` starts the
model at that symbol (Spike still starts at the top, in machine mode).
"""
import os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
BASE = 0x80000000
MASK = (1 << 64) - 1


def build(src, out):
    elf = os.path.join(out, "prog.elf")
    subprocess.run(["riscv64-unknown-elf-gcc", "-march=rv64ima_zicsr", "-mabi=lp64", "-nostdlib",
                    "-nostartfiles", "-T", os.path.join(HERE, "link.ld"), "-o", elf, src], check=True)
    binf = os.path.join(out, "prog.bin")
    subprocess.run(["riscv64-unknown-elf-objcopy", "-O", "binary", "-j", ".text", elf, binf], check=True)
    data = open(binf, "rb").read()
    return elf, [int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data), 4)]


def spike(elf):
    r = subprocess.run(["spike", "-l", "--log-commits", "--isa=rv64ima", elf],
                       capture_output=True, text=True, timeout=60)
    regs = {}
    for line in r.stderr.splitlines():
        m = re.match(r"core\s+0: \d+ 0x([0-9a-f]+) \(0x[0-9a-f]+\)(.*)", line)
        if not m or int(m.group(1), 16) < BASE:
            continue
        for w in re.finditer(r"\bx(\d+)\s+0x([0-9a-f]+)", m.group(2)):
            if w.group(1) != "0":
                regs[int(w.group(1))] = int(w.group(2), 16)
    return regs


def entry(elf, name):
    r = subprocess.run(["riscv64-unknown-elf-nm", elf], capture_output=True, text=True, check=True)
    for line in r.stdout.splitlines():
        v, _, sym = line.split()
        if sym == name:
            return int(v, 16) - BASE
    sys.exit(f"no symbol {name}")


def model(words, out, pc=0):
    src = os.path.join(out, "model.rue")
    with open(src, "w") as f:
        f.write("import Models.Rv64\nopen Rv64\n\ndef prog : List Nat := [%s]\n\n" % ", ".join(map(str, words)))
        f.write("def main : IO Unit := do\n")
        f.write(("  let m := Machine.run 2000 (Machine.boot (loadAt prog 0 ⟨%d, fun _ => 0, fun _ => 0⟩))\n") % pc)
        f.write("  IO.println (String.intercalate \" \" ((List.range 32).map (fun r => toString (m.cpu.reg r))))\n")
    env = dict(os.environ, RUE_PATH=os.path.join(ROOT, "lib"))
    ruec = os.environ.get("RUEC") or os.path.join(ROOT, "target", "debug", "ruec")
    r = subprocess.run([ruec, "run", src],
                       capture_output=True, text=True, env=env, timeout=600)
    if r.returncode != 0:
        sys.exit("ruec failed:\n" + r.stdout + r.stderr)
    return [int(x) for x in r.stdout.split()]


def compare(src):
    addr, start = set(), None
    for line in open(src):
        e = re.search(r"#\s*entry:\s*(\w+)", line)
        if e:
            start = e.group(1)
        m = re.search(r"#\s*addr:(.*)", line)
        if m:
            addr |= {int(x[1:]) for x in m.group(1).split()}
    with tempfile.TemporaryDirectory() as out:
        elf, words = build(src, out)
        want = spike(elf)
        got = model(words, out, entry(elf, start) if start else 0)
    bad = 0
    for r, v in sorted(want.items()):
        exp = (v - BASE) & MASK if r in addr else v
        if got[r] != exp:
            print(f"{os.path.basename(src)}: x{r}: spike {v:#x}, model {got[r]:#x}")
            bad += 1
    print(f"{os.path.basename(src)}: {len(want)} registers compared, {bad} differ")
    return bad


if __name__ == "__main__":
    sys.exit(1 if sum(compare(s) for s in sys.argv[1:]) else 0)
