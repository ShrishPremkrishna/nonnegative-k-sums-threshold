import KSums.TreeText
import KSums.DataC13

/-! # The search of box C13: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC13 : SC := ⟨tabC13.g, tabC13.p₁, tabC13.p₂, tabC13.h, tabC13.W, 20250, 6363, 0⟩

def qC130 : Prob := ⟨2, bs% "n n n n f 50 v 64643 n v 64446 v 64672 n n v 0 f 53 n v 0 v 64541 n n n v 0 v 19759 n f 27 v 64672 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC131 : Prob := ⟨3, bs% "n n n n f 500 v 64643 n v 64446 v 64672 n n v 0 f 530 n f 503 v 64541 n n n v 0 v 19759 n f 270 v 64672 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC132 : Prob := ⟨3, bs% "n n n n f 500 v 64672 n v 64496 v 64672 n n v 0 f 530 n f 503 v 64585 n n n v 0 f 207 n f 270 v 64585 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC133 : Prob := ⟨2, bs% "n n n n f 50 v 64672 n v 0 f 53 n n v 64390 v 64672 n v 0 v 64404 n n n v 0 v 32798 n v 0 v 0 n n f 27 v 64585 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC134 : Prob := ⟨2, bs% "n n n n f 50 v 64604 n v 0 f 53 n n v 64422 v 64672 n v 0 v 64496 n n n v 0 v 19759 n v 0 v 0 n n f 27 v 64672 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC135 : Prob := ⟨3, bs% "n n n n f 500 v 64604 n v 0 f 530 n n v 64422 v 64672 n f 503 v 64496 n n n v 0 v 19759 n v 0 v 0 n n f 270 v 64672 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC136 : Prob := ⟨3, bs% "n n n n f 500 v 64672 n v 0 f 530 n n v 64496 v 64672 n f 503 v 64585 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64585 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC137 : Prob := ⟨2, bs% "n n n n f 50 v 64609 n v 0 f 53 n n v 0 v 32766 n v 0 v 0 n n n v 64375 v 64672 n v 0 v 64394 n n f 27 v 64507 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC138 : Prob := ⟨3, bs% "n n n n f 500 v 64672 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64394 v 64672 n f 207 v 64407 n n f 270 v 64407 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC139 : Prob := ⟨3, bs% "n n n n f 500 v 64609 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64424 v 64672 n f 207 v 64507 n n f 270 v 64507 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1310 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64672 n v 0 n v 64672 f 2", [false, true], [[1, 1]]⟩
def qC1311 : Prob := ⟨1, bs% "n n f 5 v 64672 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1312 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1313 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 62740 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1314 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63563 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1315 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63536 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1316 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63505 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1317 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63526 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1318 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63501 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1319 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63538 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1320 : Prob := ⟨1, bs% "n n n f 5 v 0 v 64551 n v 0 n v 64672 f 2", [false, true], [[1, 1]]⟩
def qC1321 : Prob := ⟨1, bs% "n n f 5 v 64551 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1322 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63570 n n v 0 v 64360 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1323 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63570 n n v 0 v 64349 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1324 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64350 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1325 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63508 n n v 0 v 64328 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1326 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63552 n n v 0 v 64427 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1327 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63546 n n v 0 v 64409 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1328 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63508 n n v 0 v 64409 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1329 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63570 n n v 0 v 64567 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1330 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63516 n n v 0 v 64569 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1331 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63409 n n v 0 v 64672 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1332 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63533 n n v 0 v 64667 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1333 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64652 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1334 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64661 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1335 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63538 n n v 0 v 64662 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1336 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64645 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1337 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63510 n n v 0 v 64435 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1338 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63536 n n v 0 v 64539 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1339 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64563 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1340 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64425 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1341 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64424 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1342 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64392 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1343 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63505 n n v 0 v 64371 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1344 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63530 n n v 0 v 64400 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1345 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63536 n n v 0 v 64397 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1346 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64395 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1347 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64394 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1348 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63530 n n v 0 v 64361 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1349 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64355 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1350 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64360 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1351 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64359 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1352 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64354 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1353 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64353 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1354 : Prob := ⟨1, bs% "n n n f 5 v 64485 n v 0 v 63563 n n v 0 v 64261 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1355 : Prob := ⟨1, bs% "n n n f 5 v 64488 n v 0 v 63532 n n v 0 v 64261 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1356 : Prob := ⟨1, bs% "n n n f 5 v 64407 n v 0 v 63475 n n v 0 v 64196 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1357 : Prob := ⟨1, bs% "n n n f 5 v 64432 n v 0 v 63533 n n v 0 v 64246 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1358 : Prob := ⟨1, bs% "n n n f 5 v 64424 n v 0 v 63536 n n v 0 v 64239 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1359 : Prob := ⟨1, bs% "n n n f 5 v 64424 n v 0 v 63546 n n v 0 v 64238 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1360 : Prob := ⟨1, bs% "n n n f 5 v 64424 n v 0 v 63542 n n v 0 v 64238 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1361 : Prob := ⟨1, bs% "n n n f 5 v 64474 n v 0 v 63542 n n v 0 v 64257 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1362 : Prob := ⟨1, bs% "n n n f 5 v 64470 n v 0 v 63542 n n v 0 v 64256 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1363 : Prob := ⟨1, bs% "n n n f 5 v 64472 n v 0 v 63542 n n v 0 v 64257 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1364 : Prob := ⟨1, bs% "n n n f 5 v 64467 n v 0 v 63542 n n v 0 v 64255 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1365 : Prob := ⟨1, bs% "n n n f 5 v 64485 n v 0 v 63546 n n v 0 v 64261 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1366 : Prob := ⟨1, bs% "n n n f 5 v 64483 n v 0 v 63542 n n v 0 v 64260 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1367 : Prob := ⟨1, bs% "n n n f 5 v 64485 n v 0 v 63542 n n v 0 v 64261 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1368 : Prob := ⟨1, bs% "n n n f 5 v 64494 n v 0 v 63321 n n v 0 v 64263 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1369 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63532 n n v 0 v 64319 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1370 : Prob := ⟨1, bs% "n n n f 5 v 64649 n v 0 v 63538 n n v 0 v 64311 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1371 : Prob := ⟨1, bs% "n n n f 5 v 64662 n v 0 v 63538 n n v 0 v 64315 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1372 : Prob := ⟨1, bs% "n n n f 5 v 64671 n v 0 v 63542 n n v 0 v 64319 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1373 : Prob := ⟨1, bs% "n n n f 5 v 64672 n v 0 v 63542 n n v 0 v 64319 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1374 : Prob := ⟨1, bs% "n n n f 5 v 64669 n v 0 v 63542 n n v 0 v 64318 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1375 : Prob := ⟨1, bs% "n n n f 5 v 64407 n v 0 v 63546 n n v 0 v 64195 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1376 : Prob := ⟨1, bs% "n n n f 5 v 64407 n v 0 v 63542 n n v 0 v 64193 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1377 : Prob := ⟨1, bs% "n n n f 5 v 64407 n v 0 v 63542 n n v 0 v 64195 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1378 : Prob := ⟨1, bs% "n n n f 5 v 64404 n v 0 v 63904 n n v 0 v 63904 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1379 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64672 f 53 n n v 64672 v 0 n v 64672 v 64638 n n n v 0 v 0 n v 19809 v 0 n n f 27 v 0 n v 64672 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1380 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64672 f 530 n n v 64672 f 503 n v 64672 v 64672 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64672 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1381 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64672 f 53 n n v 0 v 0 n v 19725 v 0 n n n v 64458 v 0 n v 64672 v 64395 n n f 27 v 0 n v 64647 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1382 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64672 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64672 f 207 n v 64672 v 64559 n n f 270 v 0 n v 64647 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1383 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64488 f 530 n f 503 v 0 n n n v 64488 f 207 n f 270 v 0 n n v 64672 v 64404 n v 64418 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC130 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9277129359360, 1099511627776⟩
def nC131 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 9895604649984, 1099511627776⟩
def nC133 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 9895604649984, 1099511627776⟩

end KSums
