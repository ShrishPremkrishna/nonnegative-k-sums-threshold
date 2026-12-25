import KSums.TreeText
import KSums.DataC23

/-! # The search of box C23: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC23 : SC := ⟨tabC23.g, tabC23.p₁, tabC23.p₂, tabC23.h, tabC23.W, 20155, 10570, 3053⟩

def qC230 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 64648 v 64648 n n v 0 f 53 n v 0 v 64648 n n n v 0 v 14160 n f 27 v 64648 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC231 : Prob := ⟨3, bs% "n n n n f 500 v 64648 n v 64648 v 64648 n n v 0 f 530 n f 503 v 64648 n n n v 0 v 14160 n f 270 v 64648 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC232 : Prob := ⟨3, bs% "n n n n f 500 v 64648 n v 64648 v 64648 n n v 0 f 530 n f 503 v 64648 n n n v 0 f 207 n f 270 v 64648 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC233 : Prob := ⟨1, bs% "n n f 5 v 64648 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC234 : Prob := ⟨1, bs% "n n f 5 v 64519 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC235 : Prob := ⟨2, bs% "n n n n f 50 v 64480 n v 0 f 53 n n v 0 v 18163 n v 0 v 0 n n n v 64380 v 64648 n v 0 v 64397 n n f 27 v 64406 n v 0 f 20", [true, false, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC236 : Prob := ⟨3, bs% "n n n n f 500 v 64480 n v 0 f 530 n n v 0 v 18163 n v 0 v 0 n n n v 64380 v 64648 n f 503 v 64397 n n f 270 v 64406 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 0, 1]]⟩
def qC237 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 21010 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC238 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20958 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC239 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20911 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2310 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20900 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2311 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20901 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2312 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20867 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2313 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20877 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2314 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20852 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2315 : Prob := ⟨3, bs% "n n n n f 500 v 64648 n v 0 f 530 n n v 64648 v 64648 n f 503 v 64648 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64648 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2316 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20805 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2317 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20832 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2318 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20751 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2319 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20318 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2320 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 19604 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2321 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 19334 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2322 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 19174 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2323 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 18154 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2324 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 18578 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2325 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 17466 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2326 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 14160 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC2327 : Prob := ⟨3, bs% "n n n n f 500 v 64648 n v 0 f 530 n n v 64648 v 64648 n f 503 v 64648 n n n v 0 v 14160 n v 0 v 0 n n f 270 v 64648 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2328 : Prob := ⟨3, bs% "n n n n f 500 v 64648 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64648 v 64648 n f 207 v 64648 n n f 270 v 64648 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC2329 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 21207 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2330 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20961 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2331 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20923 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2332 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20912 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2333 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20866 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2334 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20802 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2335 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20759 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2336 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 20551 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2337 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 18503 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2338 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 17542 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2339 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 64648 v 64648 n v 0 v 64648 n n n v 0 v 14293 n v 0 v 0 n n f 27 v 64648 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC2340 : Prob := ⟨3, bs% "n n n n f 500 v 64648 n v 0 f 530 n n v 64648 v 64648 n f 503 v 64648 n n n v 0 v 14293 n v 0 v 0 n n f 270 v 64648 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2341 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 0 v 21010 n v 0 v 0 n n n v 64648 v 64648 n v 0 v 64648 n n f 27 v 64648 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2342 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 0 v 20888 n v 0 v 0 n n n v 64648 v 64648 n v 0 v 64648 n n f 27 v 64648 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2343 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 0 v 20877 n v 0 v 0 n n n v 64648 v 64648 n v 0 v 64648 n n f 27 v 64648 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2344 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 0 v 20564 n v 0 v 0 n n n v 64648 v 64648 n v 0 v 64648 n n f 27 v 64648 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2345 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 0 v 20332 n v 0 v 0 n n n v 64648 v 64648 n v 0 v 64648 n n f 27 v 64648 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2346 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 0 v 18641 n v 0 v 0 n n n v 64648 v 64648 n v 0 v 64648 n n f 27 v 64648 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2347 : Prob := ⟨2, bs% "n n n n f 50 v 64648 n v 0 f 53 n n v 0 v 18154 n v 0 v 0 n n n v 64648 v 64648 n v 0 v 64648 n n f 27 v 64648 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2348 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 0 v 0 n n n v 64521 v 0 n v 64648 v 64415 n n f 27 v 0 n v 64585 f 20", [true, false, true, false], [[1, 0, 0], [0, 1, 0]]⟩
def qC2349 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64648 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64521 v 0 n v 64648 v 64415 n n f 270 v 0 n v 64585 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2350 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 14160 v 0 n n n v 64546 v 0 n v 64648 v 64485 n n f 27 v 0 n v 64611 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2351 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 18641 v 0 n n n v 64552 v 0 n v 64648 v 64517 n n f 27 v 0 n v 64636 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2352 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 19174 v 0 n n n v 64554 v 0 n v 64648 v 64521 n n f 27 v 0 n v 64637 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2353 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 19168 v 0 n n n v 64552 v 0 n v 64648 v 64521 n n f 27 v 0 n v 64637 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2354 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 19174 v 0 n n n v 64554 v 0 n v 64648 v 64523 n n f 27 v 0 n v 64637 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2355 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 17542 v 0 n n n v 64548 v 0 n v 64648 v 64519 n n f 27 v 0 n v 64623 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2356 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 18639 v 0 n n n v 64550 v 0 n v 64648 v 64533 n n f 27 v 0 n v 64632 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2357 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 19168 v 0 n n n v 64550 v 0 n v 64648 v 64538 n n f 27 v 0 n v 64636 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2358 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 18641 v 0 n n n v 64550 v 0 n v 64648 v 64538 n n f 27 v 0 n v 64634 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2359 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 21010 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2360 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20924 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2361 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20924 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2362 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20866 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2363 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20866 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2364 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 0 v 0 n v 18641 v 0 n n n v 64550 v 0 n v 64648 v 64540 n n f 27 v 0 n v 64636 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2365 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 21010 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2366 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20958 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2367 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20958 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2368 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20924 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2369 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20911 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2370 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20911 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2371 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20912 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2372 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20912 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2373 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20923 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2374 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20877 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2375 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20877 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2376 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20877 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2377 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20888 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2378 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20867 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2379 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20867 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2380 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20865 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2381 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20865 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2382 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20851 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2383 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20851 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2384 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20850 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2385 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20832 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2386 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20832 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2387 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20833 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2388 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20657 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2389 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20664 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2390 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20564 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2391 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 19909 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2392 : Prob := ⟨1, bs% "n n n n f 5 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 19958 v 0 n n v 0 v 0 n v 64648 f 2", [false, true, true, false], [[1, 0]]⟩
def qC2393 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 v 0 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 19958 v 0 n n f 53 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC2394 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 20100 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2395 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 18503 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2396 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 18639 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2397 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 14293 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2398 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 16316 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC2399 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64648 f 530 n n v 64648 f 503 n v 64648 v 64648 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64648 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC23100 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64558 f 53 n n v 0 v 0 n v 20866 v 0 n n n v 64384 v 0 n v 64648 v 64346 n n f 27 v 0 n v 64453 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC23101 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64558 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64558 f 207 n v 64648 v 64402 n n f 270 v 0 n v 64453 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC23102 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 18641 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC23103 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64648 f 53 n n v 64648 v 0 n v 64648 v 64648 n n n v 0 v 0 n v 16291 v 0 n n f 27 v 0 n v 64648 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC23104 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64531 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64432 f 207 n v 64648 v 64400 n n f 270 v 0 n v 64430 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC23105 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64648 f 530 n f 503 v 0 n n n v 64648 f 207 n f 270 v 0 n n v 64648 v 64648 n v 64648 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC230 : Nd := ⟨[⟨true, 962072674304, 1099511627776⟩, ⟨false, 1065151889408, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 807990722559, 1120986464256, 1099511627776⟩
def nC231 : Nd := ⟨[⟨true, 962072674304, 1099511627776⟩, ⟨false, 1030792151040, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 905164357631, 1037771472895, 1099511627776⟩
def nC232 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 639950127103, 1170378588159, 1099511627776⟩
def nC233 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 9895604649984, 1099511627776⟩
def nC235 : Nd := ⟨[⟨true, 962072674304, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 1082331758592, 2164663517184, 1099511627776⟩

end KSums
