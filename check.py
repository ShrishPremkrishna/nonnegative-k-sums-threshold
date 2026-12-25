"""Checks of the numbers in paper/threshold.tex against the Lean files, and of small computations in the text.
Not needed for the proof. Run: python3 check.py"""
import re
from collections import Counter
from fractions import Fraction as F
from math import comb, sqrt
from pathlib import Path

here = Path(__file__).resolve().parent
lean = here / 'lean' / 'KSums'
tex = (here / 'paper' / 'threshold.tex').read_text()
source = {f.stem: f.read_text() for f in lean.glob('*.lean')}
near = lambda x, y, eps=1e-9: abs(x - y) < eps


def frac(s):
    s = s.strip()
    return F(1, 3) if s == r'$\frac13$' else F('0' + s if s.startswith('.') else s.replace(' ', ''))


def depth(outcomes):
    """Number of revealed bits: the depth of the tree of outcomes, written in prefix order."""
    stack = []
    for w in reversed(outcomes.split()):
        if w == 'n':
            stack.append(1 + max(stack.pop(), stack.pop()))
        elif w in 'vf':
            stack.append(0)
    assert len(stack) == 1
    return stack[0]


# --- the introduction -------------------------------------------------------------------------------------------------
for k in range(1, 40):
    N = None
    for n in range(3 * k + 1, 5 * k + 12):
        crossed = k * (n - 1) * (n - 2) <= (n - k) * (n - k - 1) * (n - k - 2)
        assert crossed == (comb(n - 1, k - 1) <= comb(n - 3, k))
        assert crossed or N is None  # (1.1) passes from n to n + 1
        N = N or (n if crossed else None)
lo, hi = 0.0, 1.0
for _ in range(80):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if (1 - mid) ** 3 > mid else (lo, mid)
assert int(lo * 10**6) == 317672 and int(10**6 / lo) == 3147899
k = 10**9
n = int(k / lo) - 10
while k * (n - 1) * (n - 2) > (n - k) * (n - k - 1) * (n - k - 2):
    n += 1
assert k / lo - 1e-3 <= n <= k / lo + 7
# three times 7 and seven times 3 in the case k = 3, n = 10: C(7, 3) = 35 < 36 = C(9, 2)
assert comb(7, 3) == 35 < comb(9, 2)

# --- Table 1 against the Lean files -----------------------------------------------------------------------------------
boxes = {}
for name, text in source.items():
    if m := re.search(r'def boxC(\d\d) : Box := ⟨(.*?)⟩', text):
        boxes[int(m[1])] = [frac(x) for x in m[2].split(',')]
nodes, ties, kinds = Counter(), Counter(), Counter()
problems, inside = {}, {}
for name, text in source.items():
    if not (m := re.match(r'Tree([CS]\d\d)', name)):
        continue
    for part in re.split(r'(?m)^(?=noncomputable def |def |theorem )', text)[1:]:
        kind = re.match(r'(?:noncomputable def|def|theorem) ([a-z]+)', part)[1]
        for tree in re.findall(r'tree% "([^"]*)"', part):
            words = tree.split()
            count = sum(w in 'lhytr' for w in words)
            leaves = [words[i + 1] for i, w in enumerate(words) if w == 'l']
            if kind == 't':  # the main search; a leaf of kind 4 refers to a node that is searched in another theorem
                nodes[m[1]] += count - leaves.count('4')
                kinds.update(leaves)
        if q := re.search(r'def (\w+) : Prob := ⟨(\d+), bs% "([^"]*)", \[.*?\], (\[\[.*?\]\])⟩', part, re.S):
            problems[q[1]] = (int(q[2]), depth(q[3]), eval(q[4]))
        if q := re.search(r'(q\w+)\.run \w+ \[([^\]]+)\]', part, re.S):  # problems used inside this one
            inside[q[1]] = [x.strip() for x in q[2].split(',')]
rows = re.search(r'\\midrule\n(.*?)\\bottomrule', tex, re.S)[1].replace('\\midrule', '')
table = []
for row in rows.split('\\\\'):
    cells = [c.strip() for c in row.split('&')]
    table += [cells[i:i + 5] for i in (0, 5) if len(cells) >= i + 5 and cells[i]]
table.sort(key=lambda r: frac(r[0]))
assert len(table) == len(boxes) == 25 and '$25$ intervals' in tex
for i, (p1, p2, L1, s1, count) in enumerate(table, 1):
    q1, q2, t, h, L, s = boxes[i]
    assert (frac(p1), frac(p2), frac(L1)) == (q1, q2, L), i
    assert s == (frac(s1) if s1 else -1), i
    assert int(count) == nodes[f'C{i:02}'], (i, count, nodes[f'C{i:02}'])
    assert h == (F(6, 25) if q1 >= F(8, 25) else F(1, 4))
    assert i == 1 or q1 == boxes[i - 1][1]
    top = min(float(q2), float((1 - q1) ** 3), lo)  # an upper bound for t(p) on the interval, sharp here
    assert 0.9e-8 < float(t) - top < 3e-8, (i, float(t) - top)
assert boxes[1][0] == F(1, 4) and boxes[25][1] == F(1, 3)
ends = {}
for i in range(1, 8):
    m = re.search(r'theorem sourceS0\d \(b : ℝ\) \(h1 : (.*?) ≤ b\) \(h2 : b ≤ (.*?)\).*: ([\d /]+) ≤ pr b l 0', source[f'BoxS{i:02}'])
    ends[i] = [frac(m[j]) for j in (1, 2, 3)]
cuts = [F(1, 3), F('.35'), F('.37'), F('.39'), F('.41'), F('.44'), F('.4706')]
assert [ends[i] for i in range(1, 7)] == [[a, b, F(1, 4)] for a, b in zip(cuts, cuts[1:])]
assert ends[7] == [F('.47'), F(1, 2), F(6, 25)]
assert max(v for name, v in nodes.items() if name[0] == 'S') == 92 and 'at most $92$ nodes' in tex
print('Table 1:', len(boxes), 'intervals,', sum(nodes.values()), 'nodes')

# --- ties and rules ---------------------------------------------------------------------------------------------------
def whole_sum(name):
    """One variable, the sum of all revealed coefficients. In an inner problem the last entry of u belongs to the outer variable."""
    d, bits, u = problems[name]
    if d != 1 or u != [[1] * len(u[0])]:
        return False
    return len(u[0]) == bits or any(whole_sum(o) for o, names in inside.items() if name in names)


total, single = len(problems), sum(map(whole_sum, problems))
assert single == sum(d == 1 and u == [[1] * len(u[0])] for d, _, u in problems.values())
inner = {x for names in inside.values() for x in names}
assert f'${len(inner)}$ problems that are used inside ${len(inside)}$ others' in tex, (len(inner), len(inside))
assert f'This happens ${kinds["4"]}$ times' in tex, kinds['4']
assert f'uses ${total}$ homogeneous problems' in tex and f'In ${single}$ of them' in tex, (total, single)
assert {bits for _, bits, _ in problems.values()} == {2, 3, 4} and max(d for d, _, _ in problems.values()) == 3
assert kinds['6'] == 1  # rule (vi), in the last interval
data = sum(len(text.encode()) for name, text in source.items() if re.match(r'(Data|Tree)[CS]\d', name)) / 1e6
assert round(data) == int(re.search(r'about \$(\d+)\$~MB', tex)[1]), data
print('Homogeneous problems:', total, '- with one variable, the sum of all coefficients:', single, '- data: %.1f MB' % data)

# --- Lemma 3.5 with the constants of Table 1 (floating point; Lean proves it) -----------------------------------------
def star(beta, alpha, h, L1):
    r = sqrt(alpha)
    f = lambda L: beta * (1 + beta) / 2 * r * (1 - (1 + alpha) * L / 2) + (1 + beta * (1 - beta) / 2) * alpha * L
    return f(0) < h and f(L1) < h


for i, box in boxes.items():
    p1, p2, _, h, L1, s1 = map(float, box)
    b1, beta = p1 / (1 - p1), p2 / (1 - p2)
    if b1 >= (1 - p1) ** 2:
        assert star(beta, b1 - (b1 - (1 - p1) ** 2) / L1, h, L1), i
    else:
        assert star(beta, beta, h, L1), i
    if s1 > 0:
        xi, mu, u1 = 1 / b1, b1 - 1 / 3, (1 - p1) * s1 / ((1 - p1) * s1 + p1)
        assert xi * u1 <= 1 / 4 and star(beta, xi, mu**2 / (mu**2 + s1 * beta * (1 - beta)), u1), i
assert 0.045 < min(b[4] for b in boxes.values()) and max(b[4] for b in boxes.values()) < 0.395  # "about 0.05 to 0.39"

# --- small constants of Sections 5 to 8 -------------------------------------------------------------------------------
assert 36 / sqrt(3 / 16) <= 84 and (1 / (2 * 3.14159) + 1) * 4 < 9
assert 12 / 5 * 25 / 4 == 15
assert 1 / (4 * sqrt(2)) < 0.177 and 1 / 5 - 0.177 >= 0.02
phi = lambda x: (x - 1 / 3 - 1 / 200) ** 2 / ((x - 1 / 3 - 1 / 200) ** 2 + 0.1001 * x * (1 - x))
assert phi(31 / 69) >= 0.331 and 0.46**1.5 <= 0.312 and phi(0.46) >= 0.373 and 0.5**1.5 <= 0.354
assert min(phi(x) - x**1.5 for x in (31 / 69 + i * (1 / 2 - 31 / 69) / 1000 for i in range(1001))) > 0.03
assert 0.331 - 0.312 >= 0.019 - 1e-12 and 0.373 - 0.354 >= 0.019 - 1e-12
assert 0.69**3 * 0.99 > 0.325

commit = re.search(r'at commit \\texttt\{(\w+)\}', tex)[1]
assert re.search(r'"rev": "' + commit, (here / 'lean' / 'lake-manifest.json').read_text())

# --- the Lean names in the paper and in claims.md ---------------------------------------------------------------------
declared = set()
for text in source.values():
    declared |= {n.split('.')[-1] for n in re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|structure) (\S+)', text)}
    declared |= set(re.findall(r'(?m)^  (\w+) :', text))
names = {n.replace('\\_', '_').split('.')[-1].split(' ')[0] for n in re.findall(r'\\texttt\{([^}]*)\}', tex) if not re.search(r'\.(lean|md|sh)$|^[0-9a-f]{10}$', n)}
names |= {n.split('.')[-1] for n in re.findall(r'`([A-Za-z][\w.₁₂]*)`', (here / 'claims.md').read_text()) if not n.endswith('.py')}
missing = names - declared - set(source) - {'KSums', 'propext', 'choice', 'sound', 'decide', 'native_decide', 'tex'}
assert not missing, missing
print('Lean names found:', len(names))
print('all checks passed')
