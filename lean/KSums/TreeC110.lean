import KSums.TreeText
import KSums.DataC11

/-! # The search of box C11: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC11 : SC := ⟨tabC11.g, tabC11.p₁, tabC11.p₂, tabC11.h, tabC11.W, 19922, 8172, 0⟩

def qC110 : Prob := ⟨2, bs% "n n n n f 50 v 64618 n v 64415 v 64680 n n v 0 f 53 n v 0 v 64510 n n n v 0 v 19237 n f 27 v 64680 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC111 : Prob := ⟨3, bs% "n n n n f 500 v 64618 n v 64415 v 64680 n n v 0 f 530 n f 503 v 64510 n n n v 0 v 19237 n f 270 v 64680 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC112 : Prob := ⟨3, bs% "n n n n f 500 v 64655 n v 64465 v 64680 n n v 0 f 530 n f 503 v 64554 n n n v 0 f 207 n f 270 v 64554 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC113 : Prob := ⟨2, bs% "n n n n f 50 v 64655 n v 0 f 53 n n v 64354 v 64680 n v 0 v 64372 n n n v 0 v 32101 n v 0 v 0 n n f 27 v 64554 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC114 : Prob := ⟨2, bs% "n n n n f 50 v 64578 n v 0 f 53 n n v 64390 v 64680 n v 0 v 64465 n n n v 0 v 19237 n v 0 v 0 n n f 27 v 64680 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC115 : Prob := ⟨3, bs% "n n n n f 500 v 64578 n v 0 f 530 n n v 64390 v 64680 n f 503 v 64465 n n n v 0 v 19237 n v 0 v 0 n n f 270 v 64680 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC116 : Prob := ⟨3, bs% "n n n n f 500 v 64655 n v 0 f 530 n n v 64465 v 64680 n f 503 v 64554 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64554 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC117 : Prob := ⟨2, bs% "n n n n f 50 v 64586 n v 0 f 53 n n v 0 v 32071 n v 0 v 0 n n n v 64340 v 64680 n v 0 v 64358 n n f 27 v 64477 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC118 : Prob := ⟨3, bs% "n n n n f 500 v 64658 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64358 v 64680 n f 207 v 64375 n n f 270 v 64375 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC119 : Prob := ⟨3, bs% "n n n n f 500 v 64586 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64393 v 64680 n f 207 v 64477 n n f 270 v 64477 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1110 : Prob := ⟨1, bs% "n n f 5 v 64680 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1111 : Prob := ⟨1, bs% "n n f 5 v 64529 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1112 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64680 f 53 n n v 64680 v 0 n v 64680 v 64644 n n n v 0 v 0 n v 19249 v 0 n n f 27 v 0 n v 64680 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1113 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64680 f 530 n n v 64680 f 503 n v 64680 v 64680 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64680 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1114 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64680 f 53 n n v 0 v 0 n v 19201 v 0 n n n v 64468 v 0 n v 64680 v 64368 n n f 27 v 0 n v 64651 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1115 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64680 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64680 f 207 n v 64680 v 64566 n n f 270 v 0 n v 64651 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1116 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64497 f 530 n f 503 v 0 n n n v 64497 f 207 n f 270 v 0 n n v 64680 v 64378 n v 64391 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC110 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 8967891714048, 1099511627776⟩
def nC111 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC112 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩

end KSums
