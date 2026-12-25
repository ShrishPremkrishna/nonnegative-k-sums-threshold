import KSums.TreeText
import KSums.DataC24

/-! # The search of box C24: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC24 : SC := ⟨tabC24.g, tabC24.p₁, tabC24.p₂, tabC24.h, tabC24.W, 20065, 10892, 3008⟩

def qC240 : Prob := ⟨2, bs% "n n n n f 50 v 64305 n v 64274 v 64641 n n v 0 f 53 n v 0 v 64289 n n n v 0 v 20839 n f 27 v 64334 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC241 : Prob := ⟨3, bs% "n n n n f 500 v 64305 n v 64274 v 64641 n n v 0 f 530 n f 503 v 64289 n n n v 0 v 20839 n f 270 v 64334 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC242 : Prob := ⟨3, bs% "n n n n f 500 v 64319 n v 64289 v 64641 n n v 0 f 530 n f 503 v 64304 n n n v 0 f 207 n f 270 v 64304 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC243 : Prob := ⟨2, bs% "n n n n f 50 v 64319 n v 0 f 53 n n v 64229 v 64641 n v 0 v 64253 n n n v 0 v 21072 n v 0 v 0 n n f 27 v 64304 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC244 : Prob := ⟨2, bs% "n n n n f 50 v 64305 n v 0 f 53 n n v 64274 v 64641 n v 0 v 64289 n n n v 0 v 20839 n v 0 v 0 n n f 27 v 64334 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC245 : Prob := ⟨3, bs% "n n n n f 500 v 64305 n v 0 f 530 n n v 64274 v 64641 n f 503 v 64289 n n n v 0 v 20839 n v 0 v 0 n n f 270 v 64334 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC246 : Prob := ⟨3, bs% "n n n n f 500 v 64319 n v 0 f 530 n n v 64289 v 64641 n f 503 v 64304 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64304 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC247 : Prob := ⟨2, bs% "n n n n f 50 v 64641 n v 0 f 53 n n v 0 v 21072 n v 0 v 0 n n n v 64641 v 64641 n v 0 v 64641 n n f 27 v 64641 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC248 : Prob := ⟨2, bs% "n n n n f 50 v 64641 n v 0 f 53 n n v 0 v 21028 n v 0 v 0 n n n v 64622 v 64641 n v 0 v 64632 n n f 27 v 64641 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC249 : Prob := ⟨2, bs% "n n n n f 50 v 64641 n v 0 f 53 n n v 0 v 20950 n v 0 v 0 n n n v 64641 v 64641 n v 0 v 64641 n n f 27 v 64641 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2410 : Prob := ⟨2, bs% "n n n n f 50 v 64641 n v 0 f 53 n n v 0 v 20690 n v 0 v 0 n n n v 64641 v 64641 n v 0 v 64641 n n f 27 v 64641 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2411 : Prob := ⟨2, bs% "n n n n f 50 v 64641 n v 0 f 53 n n v 0 v 20108 n v 0 v 0 n n n v 64522 v 64641 n v 0 v 64546 n n f 27 v 64611 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2412 : Prob := ⟨2, bs% "n n n n f 50 v 64641 n v 0 f 53 n n v 0 v 18151 n v 0 v 0 n n n v 64630 v 64641 n v 0 v 64641 n n f 27 v 64641 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2413 : Prob := ⟨2, bs% "n n n n f 50 v 64641 n v 0 f 53 n n v 0 v 14097 n v 0 v 0 n n n v 64641 v 64641 n v 0 v 64641 n n f 27 v 64641 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2414 : Prob := ⟨3, bs% "n n n n f 500 v 64641 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64526 v 64641 n f 207 v 64548 n n f 270 v 64548 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC2415 : Prob := ⟨1, bs% "n n f 5 v 64509 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC2416 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64641 f 53 n n v 64641 v 0 n v 64641 v 64641 n n n v 0 v 0 n v 21025 v 0 n n f 27 v 0 n v 64641 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2417 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64641 f 530 n n v 64641 f 503 n v 64641 v 64641 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64641 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC2418 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64641 f 53 n n v 0 v 0 n v 20925 v 0 n n n v 64419 v 0 n v 64641 v 64328 n n f 27 v 0 n v 64625 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2419 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64641 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64641 f 207 n v 64641 v 64530 n n f 270 v 0 n v 64625 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2420 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64641 f 530 n f 503 v 0 n n n v 64641 f 207 n f 270 v 0 n n v 64641 v 64530 n v 64625 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC240 : Nd := ⟨[⟨false, 962072674304, 1099511627776⟩, ⟨false, 1030792151040, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 811748818944, 947040288768, 1099511627776⟩
def nC241 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9277129359360, 1099511627776⟩
def nC242 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 9895604649984, 1099511627776⟩

end KSums
