import KSums.TreeText
import KSums.DataC21

/-! # The search of box C21: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC21 : SC := ⟨tabC21.g, tabC21.p₁, tabC21.p₂, tabC21.h, tabC21.W, 20606, 5813, 2759⟩

def qC210 : Prob := ⟨2, bs% "n n n n f 50 v 64502 n v 64392 v 64653 n n v 0 f 53 n v 0 v 64404 n n n v 0 v 20553 n f 27 v 64625 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC211 : Prob := ⟨3, bs% "n n n n f 500 v 64502 n v 64392 v 64653 n n v 0 f 530 n f 503 v 64404 n n n v 0 v 20553 n f 270 v 64625 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC212 : Prob := ⟨3, bs% "n n n n f 500 v 64546 n v 64399 v 64653 n n v 0 f 530 n f 503 v 64444 n n n v 0 f 207 n f 270 v 64444 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC213 : Prob := ⟨2, bs% "n n n n f 50 v 64546 n v 0 f 53 n n v 64347 v 64653 n v 0 v 64365 n n n v 0 v 33671 n v 0 v 0 n n f 27 v 64444 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC214 : Prob := ⟨2, bs% "n n n n f 50 v 64502 n v 0 f 53 n n v 64392 v 64653 n v 0 v 64404 n n n v 0 v 20553 n v 0 v 0 n n f 27 v 64625 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC215 : Prob := ⟨3, bs% "n n n n f 500 v 64502 n v 0 f 530 n n v 64392 v 64653 n f 503 v 64404 n n n v 0 v 20553 n v 0 v 0 n n f 270 v 64625 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC216 : Prob := ⟨3, bs% "n n n n f 500 v 64546 n v 0 f 530 n n v 64399 v 64653 n f 503 v 64444 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64444 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC217 : Prob := ⟨2, bs% "n n n n f 50 v 64653 n v 0 f 53 n n v 0 v 33854 n v 0 v 0 n n n v 64388 v 64653 n v 0 v 64403 n n f 27 v 64653 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC218 : Prob := ⟨3, bs% "n n n n f 500 v 64653 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64403 v 64653 n f 207 v 64493 n n f 270 v 64493 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC219 : Prob := ⟨3, bs% "n n n n f 500 v 64653 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64600 v 64653 n f 207 v 64653 n n f 270 v 64653 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC2110 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64653 n v 0 n v 64653 f 2", [false, true], [[1, 1]]⟩
def qC2111 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64653 n v 0 n v 64480 f 2", [false, true], [[1, 1]]⟩
def qC2112 : Prob := ⟨1, bs% "n n f 5 v 64653 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC2113 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 64653 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2114 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63414 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2115 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 62570 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2116 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63225 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2117 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63405 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2118 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63437 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2119 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2120 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63412 n n v 0 v 64653 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2121 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64493 n v 0 n v 64653 f 2", [false, true], [[1, 1]]⟩
def qC2122 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64493 n v 0 n v 64480 f 2", [false, true], [[1, 1]]⟩
def qC2123 : Prob := ⟨1, bs% "n n f 5 v 64493 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC2124 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63400 n n v 0 v 64314 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2125 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 62016 n n v 0 v 64385 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2126 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63397 n n v 0 v 64351 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2127 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63412 n n v 0 v 64344 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2128 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63428 n n v 0 v 64341 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2129 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63437 n n v 0 v 64339 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2130 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64337 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2131 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64338 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2132 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63397 n n v 0 v 64371 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2133 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64389 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2134 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64390 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2135 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64388 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2136 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64370 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2137 : Prob := ⟨1, bs% "n n n f 5 v 64388 n v 0 v 63095 n n v 0 v 64178 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2138 : Prob := ⟨1, bs% "n n n f 5 v 64469 n v 0 v 63278 n n v 0 v 64248 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2139 : Prob := ⟨1, bs% "n n n f 5 v 64627 n v 0 v 63402 n n v 0 v 64302 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2140 : Prob := ⟨1, bs% "n n n f 5 v 64653 n v 0 v 63546 n n v 0 v 64320 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2141 : Prob := ⟨1, bs% "n n n f 5 v 64624 n v 0 v 63555 n n v 0 v 64301 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2142 : Prob := ⟨1, bs% "n n n f 5 v 64624 n v 0 v 63546 n n v 0 v 64301 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2143 : Prob := ⟨1, bs% "n n n f 5 v 64620 n v 0 v 63546 n n v 0 v 64300 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2144 : Prob := ⟨1, bs% "n n n f 5 v 64386 n v 0 v 63546 n n v 0 v 64173 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2145 : Prob := ⟨1, bs% "n n n f 5 v 64388 n v 0 v 63555 n n v 0 v 64177 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2146 : Prob := ⟨1, bs% "n n n f 5 v 64387 n v 0 v 63546 n n v 0 v 64176 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2147 : Prob := ⟨1, bs% "n n n f 5 v 64388 n v 0 v 63546 n n v 0 v 64178 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2148 : Prob := ⟨1, bs% "n n n f 5 v 64386 n v 0 v 63546 n n v 0 v 64172 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2149 : Prob := ⟨1, bs% "n n n f 5 v 64609 n v 0 v 64133 n n v 0 v 64133 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC2150 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64653 f 53 n n v 64653 v 0 n v 64653 v 64653 n n n v 0 v 0 n v 20640 v 0 n n f 27 v 0 n v 64653 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2151 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64653 f 530 n n v 64653 f 503 n v 64653 v 64653 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64653 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC2152 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64653 f 53 n n v 0 v 0 n v 20602 v 0 n n n v 64653 v 0 n v 64653 v 64589 n n f 27 v 0 n v 64653 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2153 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64653 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64653 f 207 n v 64653 v 64653 n n f 270 v 0 n v 64653 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2154 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64489 n v 64653 f 2", [true, false], [[1, 1]]⟩
def qC2155 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64489 n v 64480 f 2", [true, false], [[1, 1]]⟩
def qC2156 : Prob := ⟨1, bs% "n n f 5 v 0 n v 64489 f 2", [true, false], [[1, 1]]⟩
def qC2157 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64653 f 530 n f 503 v 0 n n n v 64653 f 207 n f 270 v 0 n n v 64653 v 64653 n v 64653 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC210 : Nd := ⟨[⟨true, 824633720832, 893353197568⟩, ⟨true, 824633720832, 893353197568⟩, ⟨true, 1099511627776, 1099511627776⟩], 1681479696384, 1821603004416, 824633720832⟩
def nC211 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC212 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC214 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩

end KSums
