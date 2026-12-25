import KSums.TieSound
import KSums.TreeC161
import KSums.TreeC162
import KSums.TreeC163

/-! # The search tree of box C16, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC16 : nth scC16.h 0 = 0 := by decide +kernel

theorem topC16 : scC16.top 36 92 = true := by decide +kernel

theorem pC160 : scC16.TieOK qC160 := Prob.run_ok hC16 (by simp) rC160
theorem pC161 : scC16.TieOK qC161 := Prob.run_ok hC16 (by simp [pC160]) rC161
theorem pC162 : scC16.TieOK qC162 := Prob.run_ok hC16 (by simp) rC162
theorem pC163 : scC16.TieOK qC163 := Prob.run_ok hC16 (by simp) rC163
theorem pC164 : scC16.TieOK qC164 := Prob.run_ok hC16 (by simp) rC164
theorem pC165 : scC16.TieOK qC165 := Prob.run_ok hC16 (by simp [pC164]) rC165
theorem pC166 : scC16.TieOK qC166 := Prob.run_ok hC16 (by simp) rC166
theorem pC167 : scC16.TieOK qC167 := Prob.run_ok hC16 (by simp) rC167
theorem pC168 : scC16.TieOK qC168 := Prob.run_ok hC16 (by simp) rC168
theorem pC169 : scC16.TieOK qC169 := Prob.run_ok hC16 (by simp) rC169
theorem pC1610 : scC16.TieOK qC1610 := Prob.run_ok hC16 (by simp) rC1610
theorem pC1611 : scC16.TieOK qC1611 := Prob.run_ok hC16 (by simp) rC1611
theorem pC1612 : scC16.TieOK qC1612 := Prob.run_ok hC16 (by simp) rC1612
theorem pC1613 : scC16.TieOK qC1613 := Prob.run_ok hC16 (by simp [pC1610, pC1611, pC1612]) rC1613
theorem pC1614 : scC16.TieOK qC1614 := Prob.run_ok hC16 (by simp) rC1614
theorem pC1615 : scC16.TieOK qC1615 := Prob.run_ok hC16 (by simp [pC1614]) rC1615
theorem pC1616 : scC16.TieOK qC1616 := Prob.run_ok hC16 (by simp) rC1616
theorem pC1617 : scC16.TieOK qC1617 := Prob.run_ok hC16 (by simp) rC1617
theorem pC1618 : scC16.TieOK qC1618 := Prob.run_ok hC16 (by simp [pC1616, pC1617]) rC1618
theorem pC1619 : scC16.TieOK qC1619 := Prob.run_ok hC16 (by simp) rC1619
theorem pC1620 : scC16.TieOK qC1620 := Prob.run_ok hC16 (by simp) rC1620
theorem pC1621 : scC16.TieOK qC1621 := Prob.run_ok hC16 (by simp [pC1619, pC1620]) rC1621
theorem pC1622 : scC16.TieOK qC1622 := Prob.run_ok hC16 (by simp) rC1622
theorem pC1623 : scC16.TieOK qC1623 := Prob.run_ok hC16 (by simp) rC1623
theorem pC1624 : scC16.TieOK qC1624 := Prob.run_ok hC16 (by simp) rC1624
theorem pC1625 : scC16.TieOK qC1625 := Prob.run_ok hC16 (by simp) rC1625
theorem pC1626 : scC16.TieOK qC1626 := Prob.run_ok hC16 (by simp) rC1626
theorem pC1627 : scC16.TieOK qC1627 := Prob.run_ok hC16 (by simp) rC1627
theorem pC1628 : scC16.TieOK qC1628 := Prob.run_ok hC16 (by simp) rC1628
theorem pC1629 : scC16.TieOK qC1629 := Prob.run_ok hC16 (by simp) rC1629
theorem pC1630 : scC16.TieOK qC1630 := Prob.run_ok hC16 (by simp) rC1630
theorem pC1631 : scC16.TieOK qC1631 := Prob.run_ok hC16 (by simp) rC1631
theorem pC1632 : scC16.TieOK qC1632 := Prob.run_ok hC16 (by simp) rC1632
theorem pC1633 : scC16.TieOK qC1633 := Prob.run_ok hC16 (by simp) rC1633
theorem pC1634 : scC16.TieOK qC1634 := Prob.run_ok hC16 (by simp) rC1634
theorem pC1635 : scC16.TieOK qC1635 := Prob.run_ok hC16 (by simp) rC1635
theorem pC1636 : scC16.TieOK qC1636 := Prob.run_ok hC16 (by simp [pC1635]) rC1636
theorem pC1637 : scC16.TieOK qC1637 := Prob.run_ok hC16 (by simp) rC1637
theorem pC1638 : scC16.TieOK qC1638 := Prob.run_ok hC16 (by simp) rC1638
theorem pC1639 : scC16.TieOK qC1639 := Prob.run_ok hC16 (by simp) rC1639
theorem pC1640 : scC16.TieOK qC1640 := Prob.run_ok hC16 (by simp) rC1640
theorem pC1641 : scC16.TieOK qC1641 := Prob.run_ok hC16 (by simp) rC1641
theorem pC1642 : scC16.TieOK qC1642 := Prob.run_ok hC16 (by simp) rC1642
theorem pC1643 : scC16.TieOK qC1643 := Prob.run_ok hC16 (by simp [pC1641, pC1642]) rC1643
theorem pC1644 : scC16.TieOK qC1644 := Prob.run_ok hC16 (by simp) rC1644
theorem kC160 : scC16.Cl nC160 := SC.runT_ok hC16 (by simp) (by simp) cC160
theorem kC161 : scC16.Cl nC161 := SC.runT_ok hC16 (by simp [kC160]) (by simp [pC161, pC162]) cC161
theorem kC162 : scC16.Cl nC162 := SC.runT_ok hC16 (by simp) (by simp [pC163, pC165, pC166, pC167, pC168, pC169, pC1613, pC1615, pC1618, pC1621]) cC162
theorem kC163 : scC16.Cl (root true 36) := SC.runT_ok hC16 (by simp [kC161, kC162]) (by simp [pC1622, pC1623, pC1624, pC1625, pC1626, pC1627, pC1628, pC1629, pC1630, pC1631, pC1632, pC1633, pC1634, pC1636]) cC163
theorem kC164 : scC16.Cl nC164 := SC.runT_ok hC16 (by simp) (by simp [pC1637, pC1638, pC1639, pC1640, pC1643]) cC164
theorem kC165 : scC16.Cl (root false 36) := SC.runT_ok hC16 (by simp [kC164]) (by simp [pC1644]) cC165

/-- The two first nodes of box C16. -/
theorem searchC16 : scC16.Cl (root true 36) ∧ scC16.Cl (root false 36) := ⟨kC163, kC165⟩

end KSums
