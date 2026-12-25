import KSums.TreeText
import KSums.DataC15

/-! # The search of box C15: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC15 : SC := ⟨tabC15.g, tabC15.p₁, tabC15.p₂, tabC15.h, tabC15.W, 20512, 4908, 0⟩

def qC150 : Prob := ⟨2, bs% "n n n n f 50 v 64557 n v 64411 v 64666 n n v 0 f 53 n v 0 v 64444 n n n v 0 v 20003 n f 27 v 64666 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC151 : Prob := ⟨3, bs% "n n n n f 500 v 64557 n v 64411 v 64666 n n v 0 f 530 n f 503 v 64444 n n n v 0 v 20003 n f 270 v 64666 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC152 : Prob := ⟨3, bs% "n n n n f 500 v 64635 n v 64444 v 64666 n n v 0 f 530 n f 503 v 64538 n n n v 0 f 207 n f 270 v 64538 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC153 : Prob := ⟨2, bs% "n n n n f 50 v 64635 n v 0 f 53 n n v 64378 v 64666 n v 0 v 64394 n n n v 0 v 33093 n v 0 v 0 n n f 27 v 64538 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC154 : Prob := ⟨2, bs% "n n n n f 50 v 64557 n v 0 f 53 n n v 64411 v 64666 n v 0 v 64444 n n n v 0 v 20003 n v 0 v 0 n n f 27 v 64666 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC155 : Prob := ⟨3, bs% "n n n n f 500 v 64557 n v 0 f 530 n n v 64411 v 64666 n f 503 v 64444 n n n v 0 v 20003 n v 0 v 0 n n f 270 v 64666 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC156 : Prob := ⟨3, bs% "n n n n f 500 v 64635 n v 0 f 530 n n v 64444 v 64666 n f 503 v 64538 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64538 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC157 : Prob := ⟨2, bs% "n n n n f 50 v 64564 n v 0 f 53 n n v 0 v 32968 n v 0 v 0 n n n v 64366 v 64666 n v 0 v 64383 n n f 27 v 64460 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC158 : Prob := ⟨3, bs% "n n n n f 500 v 64641 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64383 v 64666 n f 207 v 64397 n n f 270 v 64397 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC159 : Prob := ⟨3, bs% "n n n n f 500 v 64564 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64413 v 64666 n f 207 v 64460 n n f 270 v 64460 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1510 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 56627 n n v 0 v 64666 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1511 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 56969 n n v 0 v 64666 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1512 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64666 n v 0 n v 64666 f 2", [false, true], [[1, 1]]⟩
def qC1513 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64666 n v 0 n v 64498 f 2", [false, true], [[1, 1]]⟩
def qC1514 : Prob := ⟨1, bs% "n n f 5 v 64666 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1515 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64511 n v 0 n v 64666 f 2", [false, true], [[1, 1]]⟩
def qC1516 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64511 n v 0 n v 64498 f 2", [false, true], [[1, 1]]⟩
def qC1517 : Prob := ⟨1, bs% "n n f 5 v 64511 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1518 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 64666 n n v 0 v 64666 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1519 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 63492 n n v 0 v 64666 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1520 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 64178 n n v 0 v 64429 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1521 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 63924 n n v 0 v 64526 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1522 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 62121 n n v 0 v 64413 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1523 : Prob := ⟨1, bs% "n n n f 5 v 64398 n v 0 v 63034 n n v 0 v 64171 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1524 : Prob := ⟨1, bs% "n n n f 5 v 64548 n v 0 v 63465 n n v 0 v 64274 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1525 : Prob := ⟨1, bs% "n n n f 5 v 64536 n v 0 v 63503 n n v 0 v 64270 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1526 : Prob := ⟨1, bs% "n n n f 5 v 64524 n v 0 v 63508 n n v 0 v 64266 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1527 : Prob := ⟨1, bs% "n n n f 5 v 64530 n v 0 v 63508 n n v 0 v 64269 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1528 : Prob := ⟨1, bs% "n n n f 5 v 64534 n v 0 v 63508 n n v 0 v 64269 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1529 : Prob := ⟨1, bs% "n n n f 5 v 64522 n v 0 v 63508 n n v 0 v 64265 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1530 : Prob := ⟨1, bs% "n n n f 5 v 64648 n v 0 v 63506 n n v 0 v 64311 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1531 : Prob := ⟨1, bs% "n n n f 5 v 64642 n v 0 v 63508 n n v 0 v 64309 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1532 : Prob := ⟨1, bs% "n n n f 5 v 64646 n v 0 v 63508 n n v 0 v 64311 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1533 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 63508 n n v 0 v 64315 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1534 : Prob := ⟨1, bs% "n n n f 5 v 64660 n v 0 v 63508 n n v 0 v 64316 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1535 : Prob := ⟨1, bs% "n n n f 5 v 64399 n v 0 v 63895 n n v 0 v 63895 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1536 : Prob := ⟨1, bs% "n n n f 5 v 64666 n v 0 v 64666 n n v 0 v 64666 n v 0 f 2", [false, false, true], [[1, 0]]⟩
def qC1537 : Prob := ⟨2, bs% "n n n f 50 v 64666 n v 0 v 64666 n n f 53 v 64666 n v 0 f 20", [false, false, true], [[1, 1, 1], [0, 0, 1]]⟩
def qC1538 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64666 f 53 n n v 64666 v 0 n v 64666 v 64634 n n n v 0 v 0 n v 20028 v 0 n n f 27 v 0 n v 64666 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1539 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64666 f 530 n n v 64666 f 503 n v 64666 v 64666 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64666 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1540 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64666 f 53 n n v 0 v 0 n v 19978 v 0 n n n v 64451 v 0 n v 64666 v 64391 n n f 27 v 0 n v 64642 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1541 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64666 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64666 f 207 n v 64666 v 64555 n n f 270 v 0 n v 64642 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1542 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64536 n v 64666 f 2", [true, false], [[1, 1]]⟩
def qC1543 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64536 n v 64498 f 2", [true, false], [[1, 1]]⟩
def qC1544 : Prob := ⟨1, bs% "n n f 5 v 0 n v 64536 f 2", [true, false], [[1, 1]]⟩
def qC1545 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64666 f 530 n f 503 v 0 n n n v 64666 f 207 n f 270 v 0 n n v 64666 v 64555 n v 64642 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC150 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 8967891714048, 1099511627776⟩
def nC151 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC152 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩
def nC154 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 9895604649984, 1099511627776⟩

end KSums
