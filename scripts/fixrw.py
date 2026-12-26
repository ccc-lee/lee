"""Migrating proofs to Lee v2.0, whose `rw` no longer closes a goal by
computing or unfolding (only at reducible transparency, as Lean).

    LEE_FIXRW=/tmp/rw.txt lee check File.lee   # or lee build / lee test
    python3 scripts/fixrw.py /tmp/rw.txt

`LEE_FIXRW` lists each `rw` whose goal v1.x's closing `rfl` closed (and
still closes it, so one run finds them all); this script adds `; rfl`
after each (`--both`: ` <;> rfl`, which checks under v1.x too, where the
`rw` already closed the goal). Run it once over everything, then check
again without `LEE_FIXRW`.
"""
import os, sys, collections
args = [a for a in sys.argv[1:] if a != '--both']
tail = ' <;> rfl' if '--both' in sys.argv[1:] else '; rfl'
log = args[0]
sites = collections.defaultdict(set)
for line in open(log):
    f, l, c = line.rstrip('\n').split('\t')
    # The same file may be logged by an absolute and a relative path.
    f = os.path.realpath(f if f.startswith('/') else os.path.join(os.getcwd(), f))
    sites[f].add((int(l), int(c)))
total = 0
for f, ss in sites.items():
    if not os.path.exists(f):
        print('skip (no file):', f); continue
    text = open(f).read()
    lines = text.split('\n')
    starts = [0]
    for ln in lines:
        starts.append(starts[-1] + len(ln) + 1)
    inserts = []
    for (l, c) in ss:
        off = starts[l - 1] + c - 1
        if not (text.startswith('rw', off) or text.startswith('rewrite', off)):
            print('skip (not rw):', f, l, c, repr(text[off:off+20])); continue
        i = text.index('[', off)
        depth = 0
        j = i
        while True:
            ch = text[j]
            if ch == '[': depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0: break
            j += 1
        rest = text[j+1:j+40]
        if rest.lstrip(' ').startswith('at '):
            print('skip (at):', f, l, c); continue
        if rest.startswith('; rfl') or rest.startswith(' <;> rfl'):
            continue
        inserts.append(j + 1)
    for p in sorted(set(inserts), reverse=True):
        text = text[:p] + tail + text[p:]
        total += 1
    open(f, 'w').write(text)
print('inserted', total)
