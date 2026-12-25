import KSums.TieSound
import KSums.TreeC251
import KSums.TreeC252
import KSums.TreeC253

/-! # The search tree of box C25, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC25 : nth scC25.h 0 = 0 := by decide +kernel

theorem topC25 : scC25.top 36 92 = true := by decide +kernel

theorem pC250 : scC25.TieOK qC250 := Prob.run_ok hC25 (by simp) rC250
theorem pC251 : scC25.TieOK qC251 := Prob.run_ok hC25 (by simp) rC251
theorem pC252 : scC25.TieOK qC252 := Prob.run_ok hC25 (by simp) rC252
theorem pC253 : scC25.TieOK qC253 := Prob.run_ok hC25 (by simp) rC253
theorem pC254 : scC25.TieOK qC254 := Prob.run_ok hC25 (by simp) rC254
theorem pC255 : scC25.TieOK qC255 := Prob.run_ok hC25 (by simp) rC255
theorem pC256 : scC25.TieOK qC256 := Prob.run_ok hC25 (by simp) rC256
theorem pC257 : scC25.TieOK qC257 := Prob.run_ok hC25 (by simp) rC257
theorem pC258 : scC25.TieOK qC258 := Prob.run_ok hC25 (by simp) rC258
theorem pC259 : scC25.TieOK qC259 := Prob.run_ok hC25 (by simp) rC259
theorem pC2510 : scC25.TieOK qC2510 := Prob.run_ok hC25 (by simp) rC2510
theorem kC250 : scC25.Cl (root true 36) := SC.runT_ok hC25 (by simp) (by simp [pC250, pC251, pC252, pC253]) cC250
theorem kC251 : scC25.Cl (root false 36) := SC.runT_ok hC25 (by simp) (by simp [pC254, pC255, pC256, pC257, pC258, pC259, pC2510]) cC251

/-- The two first nodes of box C25. -/
theorem searchC25 : scC25.Cl (root true 36) ∧ scC25.Cl (root false 36) := ⟨kC250, kC251⟩

end KSums
