import KSums.TieSound
import KSums.TreeC111
import KSums.TreeC112
import KSums.TreeC113

/-! # The search tree of box C11, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC11 : nth scC11.h 0 = 0 := by decide +kernel

theorem topC11 : scC11.top 36 92 = true := by decide +kernel

theorem pC110 : scC11.TieOK qC110 := Prob.run_ok hC11 (by simp) rC110
theorem pC111 : scC11.TieOK qC111 := Prob.run_ok hC11 (by simp [pC110]) rC111
theorem pC112 : scC11.TieOK qC112 := Prob.run_ok hC11 (by simp) rC112
theorem pC113 : scC11.TieOK qC113 := Prob.run_ok hC11 (by simp) rC113
theorem pC114 : scC11.TieOK qC114 := Prob.run_ok hC11 (by simp) rC114
theorem pC115 : scC11.TieOK qC115 := Prob.run_ok hC11 (by simp [pC114]) rC115
theorem pC116 : scC11.TieOK qC116 := Prob.run_ok hC11 (by simp) rC116
theorem pC117 : scC11.TieOK qC117 := Prob.run_ok hC11 (by simp) rC117
theorem pC118 : scC11.TieOK qC118 := Prob.run_ok hC11 (by simp) rC118
theorem pC119 : scC11.TieOK qC119 := Prob.run_ok hC11 (by simp) rC119
theorem pC1110 : scC11.TieOK qC1110 := Prob.run_ok hC11 (by simp) rC1110
theorem pC1111 : scC11.TieOK qC1111 := Prob.run_ok hC11 (by simp) rC1111
theorem pC1112 : scC11.TieOK qC1112 := Prob.run_ok hC11 (by simp) rC1112
theorem pC1113 : scC11.TieOK qC1113 := Prob.run_ok hC11 (by simp) rC1113
theorem pC1114 : scC11.TieOK qC1114 := Prob.run_ok hC11 (by simp) rC1114
theorem pC1115 : scC11.TieOK qC1115 := Prob.run_ok hC11 (by simp) rC1115
theorem pC1116 : scC11.TieOK qC1116 := Prob.run_ok hC11 (by simp) rC1116
theorem kC110 : scC11.Cl nC110 := SC.runT_ok hC11 (by simp) (by simp) cC110
theorem kC111 : scC11.Cl nC111 := SC.runT_ok hC11 (by simp [kC110]) (by simp [pC111, pC112]) cC111
theorem kC112 : scC11.Cl nC112 := SC.runT_ok hC11 (by simp) (by simp [pC113, pC115, pC116, pC117, pC118, pC119, pC1110, pC1111]) cC112
theorem kC113 : scC11.Cl (root true 36) := SC.runT_ok hC11 (by simp [kC111, kC112]) (by simp) cC113
theorem kC114 : scC11.Cl (root false 36) := SC.runT_ok hC11 (by simp) (by simp [pC1112, pC1113, pC1114, pC1115, pC1116]) cC114

/-- The two first nodes of box C11. -/
theorem searchC11 : scC11.Cl (root true 36) ∧ scC11.Cl (root false 36) := ⟨kC113, kC114⟩

end KSums
