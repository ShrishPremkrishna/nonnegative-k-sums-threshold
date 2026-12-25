import KSums.TreeText
import KSums.DataC25

/-! # The search of box C25: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC25 : SC := ⟨tabC25.g, tabC25.p₁, tabC25.p₂, tabC25.h, tabC25.W, 19622, 14424, 3348⟩

def qC250 : Prob := ⟨3, bs% "n n n n f 500 v 64609 n v 64524 v 64638 n n v 0 f 530 n f 503 v 64568 n n n v 0 f 207 n f 270 v 64609 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC251 : Prob := ⟨1, bs% "n n f 5 v 64505 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC252 : Prob := ⟨3, bs% "n n n n f 500 v 64638 n v 0 f 530 n n v 64613 v 64638 n f 503 v 64633 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64638 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC253 : Prob := ⟨3, bs% "n n n n f 500 v 64638 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64638 v 64638 n f 207 v 64638 n n f 270 v 64638 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC254 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64638 f 530 n n v 64638 f 503 n v 64638 v 64638 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64638 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC255 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64638 f 530 n n v 64638 f 503 n v 64638 v 64636 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64638 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC256 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64638 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64535 f 207 n v 64638 v 64488 n n f 270 v 0 n v 64512 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC257 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64512 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64415 f 207 n v 64638 v 64372 n n f 270 v 0 n v 64382 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC258 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64638 f 530 n n v 64638 f 503 n v 64638 v 64633 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64638 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC259 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64638 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64570 f 207 n v 64638 v 64524 n n f 270 v 0 n v 64549 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2510 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64636 f 530 n f 503 v 0 n n n v 64553 f 207 n f 270 v 0 n n v 64638 v 64455 n v 64505 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩

end KSums
