import KSums.TreeText
import KSums.DataC19

/-! # The search of box C19: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC19 : SC := ⟨tabC19.g, tabC19.p₁, tabC19.p₂, tabC19.h, tabC19.W, 20811, 3388, 2680⟩

def qC190 : Prob := ⟨2, bs% "n n n n f 50 v 64542 n v 64420 v 64659 n n v 0 f 53 n v 0 v 64434 n n n v 0 v 20431 n f 27 v 64659 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC191 : Prob := ⟨3, bs% "n n n n f 500 v 64542 n v 64420 v 64659 n n v 0 f 530 n f 503 v 64434 n n n v 0 v 20431 n f 270 v 64659 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC192 : Prob := ⟨3, bs% "n n n n f 500 v 64626 n v 64434 v 64659 n n v 0 f 530 n f 503 v 64530 n n n v 0 f 207 n f 270 v 64530 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC193 : Prob := ⟨2, bs% "n n n n f 50 v 64626 n v 0 f 53 n n v 64387 v 64659 n v 0 v 64405 n n n v 0 v 33651 n v 0 v 0 n n f 27 v 64530 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC194 : Prob := ⟨2, bs% "n n n n f 50 v 64542 n v 0 f 53 n n v 64420 v 64659 n v 0 v 64434 n n n v 0 v 20431 n v 0 v 0 n n f 27 v 64659 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC195 : Prob := ⟨3, bs% "n n n n f 500 v 64542 n v 0 f 530 n n v 64420 v 64659 n f 503 v 64434 n n n v 0 v 20431 n v 0 v 0 n n f 270 v 64659 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC196 : Prob := ⟨3, bs% "n n n n f 500 v 64626 n v 0 f 530 n n v 64434 v 64659 n f 503 v 64530 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64530 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC197 : Prob := ⟨2, bs% "n n n n f 50 v 64626 n v 0 f 53 n n v 0 v 33651 n v 0 v 0 n n n v 64387 v 64659 n v 0 v 64405 n n f 27 v 64530 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC198 : Prob := ⟨3, bs% "n n n n f 500 v 64659 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64405 v 64659 n f 207 v 64419 n n f 270 v 64419 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC199 : Prob := ⟨3, bs% "n n n n f 500 v 64626 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64434 v 64659 n f 207 v 64530 n n f 270 v 64530 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1910 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64659 n v 0 v 56824 n n v 0 v 64659 n v 0 n v 64659 f 2", [false, false, true], [[1, 1]]⟩
def qC1911 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 56824 n n v 0 v 64659 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1912 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64659 n v 0 v 57001 n n v 0 v 64659 n v 0 n v 64659 f 2", [false, false, true], [[1, 1]]⟩
def qC1913 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 57001 n n v 0 v 64659 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1914 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64659 n v 0 n v 64659 f 2", [false, true], [[1, 1]]⟩
def qC1915 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64659 n v 0 n v 64489 f 2", [false, true], [[1, 1]]⟩
def qC1916 : Prob := ⟨1, bs% "n n f 5 v 64659 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1917 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64500 n v 0 n v 64659 f 2", [false, true], [[1, 1]]⟩
def qC1918 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64500 n v 0 n v 64489 f 2", [false, true], [[1, 1]]⟩
def qC1919 : Prob := ⟨1, bs% "n n f 5 v 64500 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1920 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 63505 n n v 0 v 64659 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1921 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 64206 n n v 0 v 64474 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1922 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 63959 n n v 0 v 64570 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1923 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64659 n v 0 v 62063 n n v 0 v 64428 n v 0 n v 64659 f 2", [false, false, true], [[1, 1]]⟩
def qC1924 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 62063 n n v 0 v 64428 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1925 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64414 n v 0 v 63209 n n v 0 v 64209 n v 0 n v 64659 f 2", [false, false, true], [[1, 1]]⟩
def qC1926 : Prob := ⟨1, bs% "n n n f 5 v 64414 n v 0 v 63209 n n v 0 v 64209 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1927 : Prob := ⟨1, bs% "n n n f 5 v 64572 n v 0 v 63474 n n v 0 v 64309 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1928 : Prob := ⟨1, bs% "n n n f 5 v 64524 n v 0 v 63505 n n v 0 v 64294 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1929 : Prob := ⟨1, bs% "n n n f 5 v 64562 n v 0 v 63632 n n v 0 v 64306 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1930 : Prob := ⟨1, bs% "n n n f 5 v 64560 n v 0 v 63643 n n v 0 v 64305 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1931 : Prob := ⟨1, bs% "n n n f 5 v 64574 n v 0 v 63643 n n v 0 v 64310 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1932 : Prob := ⟨1, bs% "n n n f 5 v 64657 n v 0 v 63621 n n v 0 v 64337 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1933 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 63632 n n v 0 v 64344 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1934 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 63632 n n v 0 v 64345 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1935 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 63643 n n v 0 v 64342 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1936 : Prob := ⟨1, bs% "n n n f 5 v 64651 n v 0 v 63643 n n v 0 v 64335 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1937 : Prob := ⟨1, bs% "n n n f 5 v 64649 n v 0 v 63643 n n v 0 v 64333 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1938 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 63643 n n v 0 v 64336 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1939 : Prob := ⟨1, bs% "n n n f 5 v 64411 n v 0 v 63923 n n v 0 v 63923 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1940 : Prob := ⟨1, bs% "n n n f 5 v 64659 n v 0 v 64659 n n v 0 v 64659 n v 0 f 2", [false, false, true], [[1, 0]]⟩
def qC1941 : Prob := ⟨2, bs% "n n n f 50 v 64659 n v 0 v 64659 n n f 53 v 64659 n v 0 f 20", [false, false, true], [[1, 1, 1], [0, 0, 1]]⟩
def qC1942 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64659 f 53 n n v 64659 v 0 n v 64659 v 64659 n n n v 0 v 0 n v 20500 v 0 n n f 27 v 0 n v 64659 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1943 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64659 f 530 n n v 64659 f 503 n v 64659 v 64659 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64659 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1944 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64491 f 53 n n v 0 v 0 n v 20395 v 0 n n n v 64399 v 0 n v 64659 v 64360 n n f 27 v 0 n v 64426 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1945 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64491 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64491 f 207 n v 64659 v 64414 n n f 270 v 0 n v 64426 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1946 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64496 n v 64659 f 2", [true, false], [[1, 1]]⟩
def qC1947 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64496 n v 64489 f 2", [true, false], [[1, 1]]⟩
def qC1948 : Prob := ⟨1, bs% "n n f 5 v 0 n v 64496 f 2", [true, false], [[1, 1]]⟩
def qC1949 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64659 f 530 n f 503 v 0 n n n v 64591 f 207 n f 270 v 0 n n v 64659 v 64546 n v 64568 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC190 : Nd := ⟨[⟨true, 773094113280, 824633720832⟩, ⟨true, 824633720832, 893353197568⟩, ⟨true, 1099511627776, 1099511627776⟩], 1536524550144, 1792611975168, 824633720832⟩
def nC191 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC192 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9586367004672, 1099511627776⟩
def nC193 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 4947802324992, 824633720832⟩
def nC195 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩

end KSums
