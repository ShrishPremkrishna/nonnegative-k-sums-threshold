import KSums.TreeText
import KSums.DataC14

/-! # The search of box C14: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC14 : SC := ⟨tabC14.g, tabC14.p₁, tabC14.p₂, tabC14.h, tabC14.W, 20381, 5642, 0⟩

def qC140 : Prob := ⟨2, bs% "n n n n f 50 v 64639 n v 64443 v 64669 n n v 0 f 53 n v 0 v 64538 n n n v 0 v 19876 n f 27 v 64669 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC141 : Prob := ⟨3, bs% "n n n n f 500 v 64639 n v 64443 v 64669 n n v 0 f 530 n f 503 v 64538 n n n v 0 v 19876 n f 270 v 64669 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC142 : Prob := ⟨3, bs% "n n n n f 500 v 64669 n v 64493 v 64669 n n v 0 f 530 n f 503 v 64581 n n n v 0 f 207 n f 270 v 64581 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC143 : Prob := ⟨2, bs% "n n n n f 50 v 64669 n v 0 f 53 n n v 64387 v 64669 n v 0 v 64402 n n n v 0 v 32959 n v 0 v 0 n n f 27 v 64581 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC144 : Prob := ⟨2, bs% "n n n n f 50 v 64599 n v 0 f 53 n n v 64418 v 64669 n v 0 v 64493 n n n v 0 v 19876 n v 0 v 0 n n f 27 v 64669 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC145 : Prob := ⟨3, bs% "n n n n f 500 v 64599 n v 0 f 530 n n v 64418 v 64669 n f 503 v 64493 n n n v 0 v 19876 n v 0 v 0 n n f 270 v 64669 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC146 : Prob := ⟨3, bs% "n n n n f 500 v 64669 n v 0 f 530 n n v 64493 v 64669 n f 503 v 64581 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64581 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC147 : Prob := ⟨2, bs% "n n n n f 50 v 64604 n v 0 f 53 n n v 0 v 32927 n v 0 v 0 n n n v 64374 v 64669 n v 0 v 64391 n n f 27 v 64504 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC148 : Prob := ⟨3, bs% "n n n n f 500 v 64669 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64391 v 64669 n f 207 v 64405 n n f 270 v 64405 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC149 : Prob := ⟨3, bs% "n n n n f 500 v 64604 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64421 v 64669 n f 207 v 64504 n n f 270 v 64504 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1410 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64669 n v 0 n v 64669 f 2", [false, true], [[1, 1]]⟩
def qC1411 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64669 n v 0 n v 64502 f 2", [false, true], [[1, 1]]⟩
def qC1412 : Prob := ⟨1, bs% "n n f 5 v 64669 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1413 : Prob := ⟨2, bs% "n n n n f 50 v 0 v 64669 n v 0 n v 64669 f 27 n n n f 53 v 0 v 64669 n v 0 n v 64669 f 20", [false, false, true], [[1, 1, 0], [0, 1, -1]]⟩
def qC1414 : Prob := ⟨1, bs% "n n n n f 5 v 0 v 64669 n v 0 n v 64669 v 0 n n n v 19982 v 0 v 64669 n v 0 n v 64669 f 2", [false, false, true], [[1, 1, 0]]⟩
def qC1415 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 64669 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 0]]⟩
def qC1416 : Prob := ⟨2, bs% "n n n f 50 v 64669 n v 0 f 53 n n f 27 v 64669 n v 0 f 20", [false, false, true], [[1, 1, 1], [1, 1, 0]]⟩
def qC1417 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63525 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1418 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 62724 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1419 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63548 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1420 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63520 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1421 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63488 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1422 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63541 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1423 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63642 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1424 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1425 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63508 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1426 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64548 n v 0 n v 64669 f 2", [false, true], [[1, 1]]⟩
def qC1427 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64548 n v 0 n v 64502 f 2", [false, true], [[1, 1]]⟩
def qC1428 : Prob := ⟨1, bs% "n n f 5 v 64548 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1429 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63524 n n v 0 v 64669 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1430 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63490 n n v 0 v 64325 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1431 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63490 n n v 0 v 64405 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1432 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63081 n n v 0 v 64556 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1433 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63490 n n v 0 v 64431 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1434 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63541 n n v 0 v 64558 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1435 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64550 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1436 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64558 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1437 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63488 n n v 0 v 64371 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1438 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63525 n n v 0 v 64361 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1439 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64370 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1440 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63541 n n v 0 v 64369 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1441 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64369 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1442 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64367 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1443 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64359 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1444 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63541 n n v 0 v 64358 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1445 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64358 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1446 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64356 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1447 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63511 n n v 0 v 64398 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1448 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63525 n n v 0 v 64394 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1449 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64398 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1450 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64393 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1451 : Prob := ⟨1, bs% "n n n f 5 v 64405 n v 0 v 63124 n n v 0 v 64193 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1452 : Prob := ⟨1, bs% "n n n f 5 v 64583 n v 0 v 63506 n n v 0 v 64295 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1453 : Prob := ⟨1, bs% "n n n f 5 v 64538 n v 0 v 63520 n n v 0 v 64278 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1454 : Prob := ⟨1, bs% "n n n f 5 v 64576 n v 0 v 63529 n n v 0 v 64292 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1455 : Prob := ⟨1, bs% "n n n f 5 v 64587 n v 0 v 63541 n n v 0 v 64296 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1456 : Prob := ⟨1, bs% "n n n f 5 v 64583 n v 0 v 63541 n n v 0 v 64295 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1457 : Prob := ⟨1, bs% "n n n f 5 v 64570 n v 0 v 63541 n n v 0 v 64290 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1458 : Prob := ⟨1, bs% "n n n f 5 v 64568 n v 0 v 63541 n n v 0 v 64289 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1459 : Prob := ⟨1, bs% "n n n f 5 v 64574 n v 0 v 63541 n n v 0 v 64291 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1460 : Prob := ⟨1, bs% "n n n f 5 v 64668 n v 0 v 63525 n n v 0 v 64322 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1461 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63529 n n v 0 v 64328 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1462 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63541 n n v 0 v 64327 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1463 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63541 n n v 0 v 64328 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1464 : Prob := ⟨1, bs% "n n n f 5 v 64656 n v 0 v 63525 n n v 0 v 64318 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1465 : Prob := ⟨1, bs% "n n n f 5 v 64654 n v 0 v 63529 n n v 0 v 64317 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1466 : Prob := ⟨1, bs% "n n n f 5 v 64402 n v 0 v 63897 n n v 0 v 63897 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1467 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64669 f 53 n n v 64669 v 0 n v 64669 v 64637 n n n v 0 v 0 n v 19900 v 0 n n f 27 v 0 n v 64669 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1468 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64669 f 530 n n v 64669 f 503 n v 64669 v 64669 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64669 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1469 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64669 f 53 n n v 0 v 0 n v 19863 v 0 n n n v 64454 v 0 n v 64669 v 64393 n n f 27 v 0 n v 64646 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1470 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64669 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64669 f 207 n v 64669 v 64558 n n f 270 v 0 n v 64646 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1471 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64581 n v 64669 f 2", [true, false], [[1, 1]]⟩
def qC1472 : Prob := ⟨1, bs% "n n n f 5 v 0 v 0 n v 64581 n v 64502 f 2", [true, false], [[1, 1]]⟩
def qC1473 : Prob := ⟨1, bs% "n n f 5 v 0 n v 64581 f 2", [true, false], [[1, 1]]⟩
def qC1474 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64669 f 530 n f 503 v 0 n n n v 64599 f 207 n f 270 v 0 n n v 64669 v 64554 n v 64574 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC140 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9277129359360, 1099511627776⟩
def nC141 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9277129359360, 1099511627776⟩

end KSums
