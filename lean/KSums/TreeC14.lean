import KSums.TieSound
import KSums.TreeC141
import KSums.TreeC142
import KSums.TreeC143

/-! # The search tree of box C14, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC14 : nth scC14.h 0 = 0 := by decide +kernel

theorem topC14 : scC14.top 36 92 = true := by decide +kernel

theorem pC140 : scC14.TieOK qC140 := Prob.run_ok hC14 (by simp) rC140
theorem pC141 : scC14.TieOK qC141 := Prob.run_ok hC14 (by simp [pC140]) rC141
theorem pC142 : scC14.TieOK qC142 := Prob.run_ok hC14 (by simp) rC142
theorem pC143 : scC14.TieOK qC143 := Prob.run_ok hC14 (by simp) rC143
theorem pC144 : scC14.TieOK qC144 := Prob.run_ok hC14 (by simp) rC144
theorem pC145 : scC14.TieOK qC145 := Prob.run_ok hC14 (by simp [pC144]) rC145
theorem pC146 : scC14.TieOK qC146 := Prob.run_ok hC14 (by simp) rC146
theorem pC147 : scC14.TieOK qC147 := Prob.run_ok hC14 (by simp) rC147
theorem pC148 : scC14.TieOK qC148 := Prob.run_ok hC14 (by simp) rC148
theorem pC149 : scC14.TieOK qC149 := Prob.run_ok hC14 (by simp) rC149
theorem pC1410 : scC14.TieOK qC1410 := Prob.run_ok hC14 (by simp) rC1410
theorem pC1411 : scC14.TieOK qC1411 := Prob.run_ok hC14 (by simp) rC1411
theorem pC1412 : scC14.TieOK qC1412 := Prob.run_ok hC14 (by simp [pC1410, pC1411]) rC1412
theorem pC1413 : scC14.TieOK qC1413 := Prob.run_ok hC14 (by simp) rC1413
theorem pC1414 : scC14.TieOK qC1414 := Prob.run_ok hC14 (by simp) rC1414
theorem pC1415 : scC14.TieOK qC1415 := Prob.run_ok hC14 (by simp) rC1415
theorem pC1416 : scC14.TieOK qC1416 := Prob.run_ok hC14 (by simp [pC1413, pC1414, pC1415]) rC1416
theorem pC1417 : scC14.TieOK qC1417 := Prob.run_ok hC14 (by simp) rC1417
theorem pC1418 : scC14.TieOK qC1418 := Prob.run_ok hC14 (by simp) rC1418
theorem pC1419 : scC14.TieOK qC1419 := Prob.run_ok hC14 (by simp) rC1419
theorem pC1420 : scC14.TieOK qC1420 := Prob.run_ok hC14 (by simp) rC1420
theorem pC1421 : scC14.TieOK qC1421 := Prob.run_ok hC14 (by simp) rC1421
theorem pC1422 : scC14.TieOK qC1422 := Prob.run_ok hC14 (by simp) rC1422
theorem pC1423 : scC14.TieOK qC1423 := Prob.run_ok hC14 (by simp) rC1423
theorem pC1424 : scC14.TieOK qC1424 := Prob.run_ok hC14 (by simp) rC1424
theorem pC1425 : scC14.TieOK qC1425 := Prob.run_ok hC14 (by simp) rC1425
theorem pC1426 : scC14.TieOK qC1426 := Prob.run_ok hC14 (by simp) rC1426
theorem pC1427 : scC14.TieOK qC1427 := Prob.run_ok hC14 (by simp) rC1427
theorem pC1428 : scC14.TieOK qC1428 := Prob.run_ok hC14 (by simp [pC1426, pC1427]) rC1428
theorem pC1429 : scC14.TieOK qC1429 := Prob.run_ok hC14 (by simp) rC1429
theorem pC1430 : scC14.TieOK qC1430 := Prob.run_ok hC14 (by simp) rC1430
theorem pC1431 : scC14.TieOK qC1431 := Prob.run_ok hC14 (by simp) rC1431
theorem pC1432 : scC14.TieOK qC1432 := Prob.run_ok hC14 (by simp) rC1432
theorem pC1433 : scC14.TieOK qC1433 := Prob.run_ok hC14 (by simp) rC1433
theorem pC1434 : scC14.TieOK qC1434 := Prob.run_ok hC14 (by simp) rC1434
theorem pC1435 : scC14.TieOK qC1435 := Prob.run_ok hC14 (by simp) rC1435
theorem pC1436 : scC14.TieOK qC1436 := Prob.run_ok hC14 (by simp) rC1436
theorem pC1437 : scC14.TieOK qC1437 := Prob.run_ok hC14 (by simp) rC1437
theorem pC1438 : scC14.TieOK qC1438 := Prob.run_ok hC14 (by simp) rC1438
theorem pC1439 : scC14.TieOK qC1439 := Prob.run_ok hC14 (by simp) rC1439
theorem pC1440 : scC14.TieOK qC1440 := Prob.run_ok hC14 (by simp) rC1440
theorem pC1441 : scC14.TieOK qC1441 := Prob.run_ok hC14 (by simp) rC1441
theorem pC1442 : scC14.TieOK qC1442 := Prob.run_ok hC14 (by simp) rC1442
theorem pC1443 : scC14.TieOK qC1443 := Prob.run_ok hC14 (by simp) rC1443
theorem pC1444 : scC14.TieOK qC1444 := Prob.run_ok hC14 (by simp) rC1444
theorem pC1445 : scC14.TieOK qC1445 := Prob.run_ok hC14 (by simp) rC1445
theorem pC1446 : scC14.TieOK qC1446 := Prob.run_ok hC14 (by simp) rC1446
theorem pC1447 : scC14.TieOK qC1447 := Prob.run_ok hC14 (by simp) rC1447
theorem pC1448 : scC14.TieOK qC1448 := Prob.run_ok hC14 (by simp) rC1448
theorem pC1449 : scC14.TieOK qC1449 := Prob.run_ok hC14 (by simp) rC1449
theorem pC1450 : scC14.TieOK qC1450 := Prob.run_ok hC14 (by simp) rC1450
theorem pC1451 : scC14.TieOK qC1451 := Prob.run_ok hC14 (by simp) rC1451
theorem pC1452 : scC14.TieOK qC1452 := Prob.run_ok hC14 (by simp) rC1452
theorem pC1453 : scC14.TieOK qC1453 := Prob.run_ok hC14 (by simp) rC1453
theorem pC1454 : scC14.TieOK qC1454 := Prob.run_ok hC14 (by simp) rC1454
theorem pC1455 : scC14.TieOK qC1455 := Prob.run_ok hC14 (by simp) rC1455
theorem pC1456 : scC14.TieOK qC1456 := Prob.run_ok hC14 (by simp) rC1456
theorem pC1457 : scC14.TieOK qC1457 := Prob.run_ok hC14 (by simp) rC1457
theorem pC1458 : scC14.TieOK qC1458 := Prob.run_ok hC14 (by simp) rC1458
theorem pC1459 : scC14.TieOK qC1459 := Prob.run_ok hC14 (by simp) rC1459
theorem pC1460 : scC14.TieOK qC1460 := Prob.run_ok hC14 (by simp) rC1460
theorem pC1461 : scC14.TieOK qC1461 := Prob.run_ok hC14 (by simp) rC1461
theorem pC1462 : scC14.TieOK qC1462 := Prob.run_ok hC14 (by simp) rC1462
theorem pC1463 : scC14.TieOK qC1463 := Prob.run_ok hC14 (by simp) rC1463
theorem pC1464 : scC14.TieOK qC1464 := Prob.run_ok hC14 (by simp) rC1464
theorem pC1465 : scC14.TieOK qC1465 := Prob.run_ok hC14 (by simp) rC1465
theorem pC1466 : scC14.TieOK qC1466 := Prob.run_ok hC14 (by simp) rC1466
theorem pC1467 : scC14.TieOK qC1467 := Prob.run_ok hC14 (by simp) rC1467
theorem pC1468 : scC14.TieOK qC1468 := Prob.run_ok hC14 (by simp) rC1468
theorem pC1469 : scC14.TieOK qC1469 := Prob.run_ok hC14 (by simp) rC1469
theorem pC1470 : scC14.TieOK qC1470 := Prob.run_ok hC14 (by simp) rC1470
theorem pC1471 : scC14.TieOK qC1471 := Prob.run_ok hC14 (by simp) rC1471
theorem pC1472 : scC14.TieOK qC1472 := Prob.run_ok hC14 (by simp) rC1472
theorem pC1473 : scC14.TieOK qC1473 := Prob.run_ok hC14 (by simp [pC1471, pC1472]) rC1473
theorem pC1474 : scC14.TieOK qC1474 := Prob.run_ok hC14 (by simp) rC1474
theorem kC140 : scC14.Cl nC140 := SC.runT_ok hC14 (by simp) (by simp [pC141, pC142]) cC140
theorem kC141 : scC14.Cl nC141 := SC.runT_ok hC14 (by simp) (by simp [pC143, pC145, pC146, pC147, pC148, pC149, pC1412, pC1416, pC1417, pC1418, pC1419, pC1420, pC1421, pC1422, pC1423, pC1424, pC1425, pC1428]) cC141
theorem kC142 : scC14.Cl (root true 36) := SC.runT_ok hC14 (by simp [kC140, kC141]) (by simp [pC1416, pC1429, pC1430, pC1431, pC1432, pC1433, pC1434, pC1435, pC1436, pC1437, pC1438, pC1439, pC1440, pC1441, pC1442, pC1443, pC1444, pC1445, pC1446, pC1447, pC1448, pC1449, pC1450, pC1451, pC1452, pC1453, pC1454, pC1455, pC1456, pC1457, pC1458, pC1459, pC1460, pC1461, pC1462, pC1463, pC1464, pC1465, pC1466]) cC142
theorem kC143 : scC14.Cl (root false 36) := SC.runT_ok hC14 (by simp) (by simp [pC1467, pC1468, pC1469, pC1470, pC1473, pC1474]) cC143

/-- The two first nodes of box C14. -/
theorem searchC14 : scC14.Cl (root true 36) ∧ scC14.Cl (root false 36) := ⟨kC142, kC143⟩

end KSums
