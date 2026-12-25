import KSums.TreeText
import KSums.DataC20

/-! # The search of box C20: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC20 : SC := ⟨tabC20.g, tabC20.p₁, tabC20.p₂, tabC20.h, tabC20.W, 20788, 3709, 2654⟩

def qC200 : Prob := ⟨2, bs% "n n n n f 50 v 64421 n v 64384 v 64656 n n v 0 f 53 n v 0 v 64398 n n n v 0 v 20426 n f 27 v 64596 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC201 : Prob := ⟨3, bs% "n n n n f 500 v 64421 n v 64384 v 64656 n n v 0 f 530 n f 503 v 64398 n n n v 0 v 20426 n f 270 v 64596 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC202 : Prob := ⟨3, bs% "n n n n f 500 v 64514 n v 64398 v 64656 n n v 0 f 530 n f 503 v 64409 n n n v 0 f 207 n f 270 v 64409 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC203 : Prob := ⟨2, bs% "n n n n f 50 v 64549 n v 0 f 53 n n v 64353 v 64656 n v 0 v 64370 n n n v 0 v 33507 n v 0 v 0 n n f 27 v 64447 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC204 : Prob := ⟨2, bs% "n n n n f 50 v 64459 n v 0 f 53 n n v 64390 v 64656 n v 0 v 64402 n n n v 0 v 20427 n v 0 v 0 n n f 27 v 64628 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC205 : Prob := ⟨3, bs% "n n n n f 500 v 64459 n v 0 f 530 n n v 64390 v 64656 n f 503 v 64402 n n n v 0 v 20427 n v 0 v 0 n n f 270 v 64628 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC206 : Prob := ⟨3, bs% "n n n n f 500 v 64549 n v 0 f 530 n n v 64402 v 64656 n f 503 v 64447 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64447 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC207 : Prob := ⟨2, bs% "n n n n f 50 v 64549 n v 0 f 53 n n v 0 v 33507 n v 0 v 0 n n n v 64353 v 64656 n v 0 v 64370 n n f 27 v 64447 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC208 : Prob := ⟨3, bs% "n n n n f 500 v 64628 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64370 v 64656 n f 207 v 64388 n n f 270 v 64388 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC209 : Prob := ⟨3, bs% "n n n n f 500 v 64549 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64402 v 64656 n f 207 v 64447 n n f 270 v 64447 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC2010 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64656 n v 0 v 56626 n n v 0 v 64656 n v 0 n v 64656 f 2", [false, false, true], [[1, 1]]⟩
def qC2011 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 56626 n n v 0 v 64656 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2012 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64656 n v 0 v 56881 n n v 0 v 64656 n v 0 n v 64656 f 2", [false, false, true], [[1, 1]]⟩
def qC2013 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 56881 n n v 0 v 64656 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2014 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64656 n v 0 n v 64656 f 2", [false, true], [[1, 1]]⟩
def qC2015 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64656 n v 0 n v 64484 f 2", [false, true], [[1, 1]]⟩
def qC2016 : Prob := ⟨1, bs% "n n f 5 v 64656 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC2017 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64497 n v 0 n v 64656 f 2", [false, true], [[1, 1]]⟩
def qC2018 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64497 n v 0 n v 64484 f 2", [false, true], [[1, 1]]⟩
def qC2019 : Prob := ⟨1, bs% "n n f 5 v 64497 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC2020 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 64656 n n v 0 v 64656 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2021 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 63460 n n v 0 v 64656 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2022 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 64177 n n v 0 v 64470 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2023 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 63922 n n v 0 v 64567 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2024 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 61993 n n v 0 v 64407 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2025 : Prob := ⟨1, bs% "n n n f 5 v 64393 n v 0 v 63142 n n v 0 v 64181 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2026 : Prob := ⟨1, bs% "n n n f 5 v 64567 n v 0 v 63424 n n v 0 v 64282 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2027 : Prob := ⟨1, bs% "n n n f 5 v 64520 n v 0 v 63426 n n v 0 v 64266 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2028 : Prob := ⟨1, bs% "n n n f 5 v 64514 n v 0 v 63574 n n v 0 v 64264 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2029 : Prob := ⟨1, bs% "n n n f 5 v 64518 n v 0 v 63574 n n v 0 v 64266 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2030 : Prob := ⟨1, bs% "n n n f 5 v 64654 n v 0 v 63431 n n v 0 v 64315 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2031 : Prob := ⟨1, bs% "n n n f 5 v 64642 n v 0 v 63574 n n v 0 v 64310 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2032 : Prob := ⟨1, bs% "n n n f 5 v 64649 n v 0 v 63574 n n v 0 v 64313 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2033 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63574 n n v 0 v 64314 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2034 : Prob := ⟨1, bs% "n n n f 5 v 64635 n v 0 v 63574 n n v 0 v 64308 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2035 : Prob := ⟨1, bs% "n n n f 5 v 64639 n v 0 v 63574 n n v 0 v 64309 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2036 : Prob := ⟨1, bs% "n n n f 5 v 64632 n v 0 v 63574 n n v 0 v 64307 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2037 : Prob := ⟨1, bs% "n n n f 5 v 64389 n v 0 v 63885 n n v 0 v 63885 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2038 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 64656 n n v 0 v 64656 n v 0 f 2", [false, false, true], [[1, 0]]⟩
def qC2039 : Prob := ⟨2, bs% "n n n f 50 v 64656 n v 0 v 64656 n n f 53 v 64656 n v 0 f 20", [false, false, true], [[1, 1, 1], [0, 0, 1]]⟩
def qC2040 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64656 f 53 n n v 64656 v 0 n v 64656 v 64592 n n n v 0 v 0 n v 20476 v 0 n n f 27 v 0 n v 64656 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2041 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64656 f 530 n n v 64656 f 503 n v 64656 v 64656 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64656 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC2042 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64656 f 53 n n v 0 v 0 n v 20476 v 0 n n n v 64656 v 0 n v 64656 v 64592 n n f 27 v 0 n v 64656 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2043 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64656 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64656 f 207 n v 64656 v 64656 n n f 270 v 0 n v 64656 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2044 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64492 n v 64656 f 2", [true, false], [[1, 1]]⟩
def qC2045 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64492 n v 64484 f 2", [true, false], [[1, 1]]⟩
def qC2046 : Prob := ⟨1, bs% "n n f 5 v 0 n v 64492 f 2", [true, false], [[1, 1]]⟩
def qC2047 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64656 f 530 n f 503 v 0 n n n v 64656 f 207 n f 270 v 0 n n v 64656 v 64656 n v 64656 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC200 : Nd := ⟨[⟨true, 824633720832, 893353197568⟩, ⟨true, 858993459200, 893353197568⟩, ⟨true, 1099511627776, 1099511627776⟩], 1594506608640, 1739461754880, 824633720832⟩
def nC201 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9277129359360, 1099511627776⟩
def nC202 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 2396591751168, 2995739688960, 824633720832⟩
def nC203 : Nd := ⟨[⟨true, 824633720832, 962072674304⟩, ⟨true, 1099511627776, 1099511627776⟩], 2995739688960, 3594887626752, 824633720832⟩
def nC204 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 4793183502336, 824633720832⟩
def nC205 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC206 : Nd := ⟨[⟨true, 618475290624, 824633720832⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 4599909974016, 824633720832⟩
def nC207 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩
def nC209 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC2010 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩

end KSums
