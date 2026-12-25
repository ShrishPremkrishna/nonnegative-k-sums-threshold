import KSums.TreeText
import KSums.DataC16

/-! # The search of box C16: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC16 : SC := ⟨tabC16.g, tabC16.p₁, tabC16.p₂, tabC16.h, tabC16.W, 20643, 4174, 0⟩

def qC160 : Prob := ⟨2, bs% "n n n n f 50 v 64551 n v 64408 v 64663 n n v 0 f 53 n v 0 v 64440 n n n v 0 v 20119 n f 27 v 64663 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC161 : Prob := ⟨3, bs% "n n n n f 500 v 64551 n v 64408 v 64663 n n v 0 f 530 n f 503 v 64440 n n n v 0 v 20119 n f 270 v 64663 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC162 : Prob := ⟨3, bs% "n n n n f 500 v 64632 n v 64440 v 64663 n n v 0 f 530 n f 503 v 64535 n n n v 0 f 207 n f 270 v 64535 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC163 : Prob := ⟨2, bs% "n n n n f 50 v 64632 n v 0 f 53 n n v 64375 v 64663 n v 0 v 64392 n n n v 0 v 33257 n v 0 v 0 n n f 27 v 64535 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC164 : Prob := ⟨2, bs% "n n n n f 50 v 64551 n v 0 f 53 n n v 64408 v 64663 n v 0 v 64440 n n n v 0 v 20119 n v 0 v 0 n n f 27 v 64663 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC165 : Prob := ⟨3, bs% "n n n n f 500 v 64551 n v 0 f 530 n n v 64408 v 64663 n f 503 v 64440 n n n v 0 v 20119 n v 0 v 0 n n f 270 v 64663 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC166 : Prob := ⟨3, bs% "n n n n f 500 v 64632 n v 0 f 530 n n v 64440 v 64663 n f 503 v 64535 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64535 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC167 : Prob := ⟨2, bs% "n n n n f 50 v 64561 n v 0 f 53 n n v 0 v 33123 n v 0 v 0 n n n v 64363 v 64663 n v 0 v 64380 n n f 27 v 64456 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC168 : Prob := ⟨3, bs% "n n n n f 500 v 64638 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64380 v 64663 n f 207 v 64395 n n f 270 v 64395 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC169 : Prob := ⟨3, bs% "n n n n f 500 v 64561 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64410 v 64663 n f 207 v 64456 n n f 270 v 64456 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1610 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64663 n v 0 v 56684 n n v 0 v 64663 n v 0 n v 64663 f 2", [false, false, true], [[1, 1]]⟩
def qC1611 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64663 n v 0 v 56684 n n v 0 v 64663 n v 0 n v 64494 f 2", [false, false, true], [[1, 1]]⟩
def qC1612 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64663 n v 0 v 56684 n n v 0 v 64663 n v 0 n v 64368 f 2", [false, false, true], [[1, 1]]⟩
def qC1613 : Prob := ⟨1, bs% "n n n f 5 v 64663 n v 0 v 56684 n n v 0 v 64663 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1614 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64663 n v 0 v 56920 n n v 0 v 64663 n v 0 n v 64663 f 2", [false, false, true], [[1, 1]]⟩
def qC1615 : Prob := ⟨1, bs% "n n n f 5 v 64663 n v 0 v 56920 n n v 0 v 64663 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1616 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64663 n v 0 n v 64663 f 2", [false, true], [[1, 1]]⟩
def qC1617 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64663 n v 0 n v 64494 f 2", [false, true], [[1, 1]]⟩
def qC1618 : Prob := ⟨1, bs% "n n f 5 v 64663 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1619 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64508 n v 0 n v 64663 f 2", [false, true], [[1, 1]]⟩
def qC1620 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64508 n v 0 n v 64494 f 2", [false, true], [[1, 1]]⟩
def qC1621 : Prob := ⟨1, bs% "n n f 5 v 64508 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1622 : Prob := ⟨1, bs% "n n n f 5 v 64663 n v 0 v 63472 n n v 0 v 64663 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1623 : Prob := ⟨1, bs% "n n n f 5 v 64663 n v 0 v 64178 n n v 0 v 64426 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1624 : Prob := ⟨1, bs% "n n n f 5 v 64663 n v 0 v 63921 n n v 0 v 64524 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1625 : Prob := ⟨1, bs% "n n n f 5 v 64663 n v 0 v 62079 n n v 0 v 64410 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1626 : Prob := ⟨1, bs% "n n n f 5 v 64396 n v 0 v 63005 n n v 0 v 64171 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1627 : Prob := ⟨1, bs% "n n n f 5 v 64545 n v 0 v 63451 n n v 0 v 64276 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1628 : Prob := ⟨1, bs% "n n n f 5 v 64533 n v 0 v 63498 n n v 0 v 64271 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1629 : Prob := ⟨1, bs% "n n n f 5 v 64543 n v 0 v 63604 n n v 0 v 64276 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1630 : Prob := ⟨1, bs% "n n n f 5 v 64529 n v 0 v 63604 n n v 0 v 64271 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1631 : Prob := ⟨1, bs% "n n n f 5 v 64652 n v 0 v 63604 n n v 0 v 64315 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1632 : Prob := ⟨1, bs% "n n n f 5 v 64648 n v 0 v 63604 n n v 0 v 64314 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1633 : Prob := ⟨1, bs% "n n n f 5 v 64655 n v 0 v 63604 n n v 0 v 64317 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1634 : Prob := ⟨1, bs% "n n n f 5 v 64397 n v 0 v 63895 n n v 0 v 63895 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1635 : Prob := ⟨1, bs% "n n n f 5 v 64663 n v 0 v 64663 n n v 0 v 64663 n v 0 f 2", [false, false, true], [[1, 0]]⟩
def qC1636 : Prob := ⟨2, bs% "n n n f 50 v 64663 n v 0 v 64663 n n f 53 v 64663 n v 0 f 20", [false, false, true], [[1, 1, 1], [0, 0, 1]]⟩
def qC1637 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64663 f 53 n n v 64663 v 0 n v 64663 v 64598 n n n v 0 v 0 n v 20156 v 0 n n f 27 v 0 n v 64663 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1638 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64663 f 530 n n v 64663 f 503 n v 64663 v 64663 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64663 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1639 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64497 f 53 n n v 0 v 0 n v 20083 v 0 n n n v 64386 v 0 n v 64663 v 64345 n n f 27 v 0 n v 64412 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1640 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64497 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64497 f 207 n v 64663 v 64400 n n f 270 v 0 n v 64412 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1641 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64499 n v 64663 f 2", [true, false], [[1, 1]]⟩
def qC1642 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64499 n v 64494 f 2", [true, false], [[1, 1]]⟩
def qC1643 : Prob := ⟨1, bs% "n n f 5 v 0 n v 64499 f 2", [true, false], [[1, 1]]⟩
def qC1644 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64629 f 530 n f 503 v 0 n n n v 64541 f 207 n f 270 v 0 n n v 64663 v 64440 n v 64488 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC160 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 4483945857024, 824633720832⟩
def nC161 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC162 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC164 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩

end KSums
