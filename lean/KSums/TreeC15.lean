import KSums.TieSound
import KSums.TreeC151
import KSums.TreeC152
import KSums.TreeC153

/-! # The search tree of box C15, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC15 : nth scC15.h 0 = 0 := by decide +kernel

theorem topC15 : scC15.top 36 92 = true := by decide +kernel

theorem pC150 : scC15.TieOK qC150 := Prob.run_ok hC15 (by simp) rC150
theorem pC151 : scC15.TieOK qC151 := Prob.run_ok hC15 (by simp [pC150]) rC151
theorem pC152 : scC15.TieOK qC152 := Prob.run_ok hC15 (by simp) rC152
theorem pC153 : scC15.TieOK qC153 := Prob.run_ok hC15 (by simp) rC153
theorem pC154 : scC15.TieOK qC154 := Prob.run_ok hC15 (by simp) rC154
theorem pC155 : scC15.TieOK qC155 := Prob.run_ok hC15 (by simp [pC154]) rC155
theorem pC156 : scC15.TieOK qC156 := Prob.run_ok hC15 (by simp) rC156
theorem pC157 : scC15.TieOK qC157 := Prob.run_ok hC15 (by simp) rC157
theorem pC158 : scC15.TieOK qC158 := Prob.run_ok hC15 (by simp) rC158
theorem pC159 : scC15.TieOK qC159 := Prob.run_ok hC15 (by simp) rC159
theorem pC1510 : scC15.TieOK qC1510 := Prob.run_ok hC15 (by simp) rC1510
theorem pC1511 : scC15.TieOK qC1511 := Prob.run_ok hC15 (by simp) rC1511
theorem pC1512 : scC15.TieOK qC1512 := Prob.run_ok hC15 (by simp) rC1512
theorem pC1513 : scC15.TieOK qC1513 := Prob.run_ok hC15 (by simp) rC1513
theorem pC1514 : scC15.TieOK qC1514 := Prob.run_ok hC15 (by simp [pC1512, pC1513]) rC1514
theorem pC1515 : scC15.TieOK qC1515 := Prob.run_ok hC15 (by simp) rC1515
theorem pC1516 : scC15.TieOK qC1516 := Prob.run_ok hC15 (by simp) rC1516
theorem pC1517 : scC15.TieOK qC1517 := Prob.run_ok hC15 (by simp [pC1515, pC1516]) rC1517
theorem pC1518 : scC15.TieOK qC1518 := Prob.run_ok hC15 (by simp) rC1518
theorem pC1519 : scC15.TieOK qC1519 := Prob.run_ok hC15 (by simp) rC1519
theorem pC1520 : scC15.TieOK qC1520 := Prob.run_ok hC15 (by simp) rC1520
theorem pC1521 : scC15.TieOK qC1521 := Prob.run_ok hC15 (by simp) rC1521
theorem pC1522 : scC15.TieOK qC1522 := Prob.run_ok hC15 (by simp) rC1522
theorem pC1523 : scC15.TieOK qC1523 := Prob.run_ok hC15 (by simp) rC1523
theorem pC1524 : scC15.TieOK qC1524 := Prob.run_ok hC15 (by simp) rC1524
theorem pC1525 : scC15.TieOK qC1525 := Prob.run_ok hC15 (by simp) rC1525
theorem pC1526 : scC15.TieOK qC1526 := Prob.run_ok hC15 (by simp) rC1526
theorem pC1527 : scC15.TieOK qC1527 := Prob.run_ok hC15 (by simp) rC1527
theorem pC1528 : scC15.TieOK qC1528 := Prob.run_ok hC15 (by simp) rC1528
theorem pC1529 : scC15.TieOK qC1529 := Prob.run_ok hC15 (by simp) rC1529
theorem pC1530 : scC15.TieOK qC1530 := Prob.run_ok hC15 (by simp) rC1530
theorem pC1531 : scC15.TieOK qC1531 := Prob.run_ok hC15 (by simp) rC1531
theorem pC1532 : scC15.TieOK qC1532 := Prob.run_ok hC15 (by simp) rC1532
theorem pC1533 : scC15.TieOK qC1533 := Prob.run_ok hC15 (by simp) rC1533
theorem pC1534 : scC15.TieOK qC1534 := Prob.run_ok hC15 (by simp) rC1534
theorem pC1535 : scC15.TieOK qC1535 := Prob.run_ok hC15 (by simp) rC1535
theorem pC1536 : scC15.TieOK qC1536 := Prob.run_ok hC15 (by simp) rC1536
theorem pC1537 : scC15.TieOK qC1537 := Prob.run_ok hC15 (by simp [pC1536]) rC1537
theorem pC1538 : scC15.TieOK qC1538 := Prob.run_ok hC15 (by simp) rC1538
theorem pC1539 : scC15.TieOK qC1539 := Prob.run_ok hC15 (by simp) rC1539
theorem pC1540 : scC15.TieOK qC1540 := Prob.run_ok hC15 (by simp) rC1540
theorem pC1541 : scC15.TieOK qC1541 := Prob.run_ok hC15 (by simp) rC1541
theorem pC1542 : scC15.TieOK qC1542 := Prob.run_ok hC15 (by simp) rC1542
theorem pC1543 : scC15.TieOK qC1543 := Prob.run_ok hC15 (by simp) rC1543
theorem pC1544 : scC15.TieOK qC1544 := Prob.run_ok hC15 (by simp [pC1542, pC1543]) rC1544
theorem pC1545 : scC15.TieOK qC1545 := Prob.run_ok hC15 (by simp) rC1545
theorem kC150 : scC15.Cl nC150 := SC.runT_ok hC15 (by simp) (by simp) cC150
theorem kC151 : scC15.Cl nC151 := SC.runT_ok hC15 (by simp) (by simp [pC153, pC155, pC156, pC157, pC158, pC159, pC1510, pC1511, pC1514, pC1517]) cC151
theorem kC152 : scC15.Cl nC152 := SC.runT_ok hC15 (by simp [kC150, kC151]) (by simp [pC151, pC152, pC1518, pC1519, pC1520, pC1521, pC1522, pC1523, pC1524, pC1525, pC1526, pC1527, pC1528, pC1529, pC1530, pC1531, pC1532, pC1533, pC1534, pC1535, pC1537]) cC152
theorem kC153 : scC15.Cl (root true 36) := SC.runT_ok hC15 (by simp [kC152]) (by simp) cC153
theorem kC154 : scC15.Cl nC154 := SC.runT_ok hC15 (by simp) (by simp [pC1538, pC1539, pC1540, pC1541, pC1544, pC1545]) cC154
theorem kC155 : scC15.Cl (root false 36) := SC.runT_ok hC15 (by simp [kC154]) (by simp) cC155

/-- The two first nodes of box C15. -/
theorem searchC15 : scC15.Cl (root true 36) ∧ scC15.Cl (root false 36) := ⟨kC153, kC155⟩

end KSums
