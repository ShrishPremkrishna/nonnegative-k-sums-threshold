import KSums.TieSound
import KSums.TreeC241
import KSums.TreeC242
import KSums.TreeC243

/-! # The search tree of box C24, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC24 : nth scC24.h 0 = 0 := by decide +kernel

theorem topC24 : scC24.top 36 92 = true := by decide +kernel

theorem pC240 : scC24.TieOK qC240 := Prob.run_ok hC24 (by simp) rC240
theorem pC241 : scC24.TieOK qC241 := Prob.run_ok hC24 (by simp [pC240]) rC241
theorem pC242 : scC24.TieOK qC242 := Prob.run_ok hC24 (by simp) rC242
theorem pC243 : scC24.TieOK qC243 := Prob.run_ok hC24 (by simp) rC243
theorem pC244 : scC24.TieOK qC244 := Prob.run_ok hC24 (by simp) rC244
theorem pC245 : scC24.TieOK qC245 := Prob.run_ok hC24 (by simp [pC244]) rC245
theorem pC246 : scC24.TieOK qC246 := Prob.run_ok hC24 (by simp) rC246
theorem pC247 : scC24.TieOK qC247 := Prob.run_ok hC24 (by simp) rC247
theorem pC248 : scC24.TieOK qC248 := Prob.run_ok hC24 (by simp) rC248
theorem pC249 : scC24.TieOK qC249 := Prob.run_ok hC24 (by simp) rC249
theorem pC2410 : scC24.TieOK qC2410 := Prob.run_ok hC24 (by simp) rC2410
theorem pC2411 : scC24.TieOK qC2411 := Prob.run_ok hC24 (by simp) rC2411
theorem pC2412 : scC24.TieOK qC2412 := Prob.run_ok hC24 (by simp) rC2412
theorem pC2413 : scC24.TieOK qC2413 := Prob.run_ok hC24 (by simp) rC2413
theorem pC2414 : scC24.TieOK qC2414 := Prob.run_ok hC24 (by simp) rC2414
theorem pC2415 : scC24.TieOK qC2415 := Prob.run_ok hC24 (by simp) rC2415
theorem pC2416 : scC24.TieOK qC2416 := Prob.run_ok hC24 (by simp) rC2416
theorem pC2417 : scC24.TieOK qC2417 := Prob.run_ok hC24 (by simp) rC2417
theorem pC2418 : scC24.TieOK qC2418 := Prob.run_ok hC24 (by simp) rC2418
theorem pC2419 : scC24.TieOK qC2419 := Prob.run_ok hC24 (by simp) rC2419
theorem pC2420 : scC24.TieOK qC2420 := Prob.run_ok hC24 (by simp) rC2420
theorem kC240 : scC24.Cl nC240 := SC.runT_ok hC24 (by simp) (by simp [pC247]) cC240
theorem kC241 : scC24.Cl nC241 := SC.runT_ok hC24 (by simp [kC240]) (by simp [pC243, pC245, pC246, pC248, pC249, pC2410, pC2411, pC2412, pC2413, pC2414, pC2415]) cC241
theorem kC242 : scC24.Cl nC242 := SC.runT_ok hC24 (by simp [kC241]) (by simp [pC241, pC242]) cC242
theorem kC243 : scC24.Cl (root true 36) := SC.runT_ok hC24 (by simp [kC242]) (by simp) cC243
theorem kC244 : scC24.Cl (root false 36) := SC.runT_ok hC24 (by simp) (by simp [pC2416, pC2417, pC2418, pC2419, pC2420]) cC244

/-- The two first nodes of box C24. -/
theorem searchC24 : scC24.Cl (root true 36) ∧ scC24.Cl (root false 36) := ⟨kC243, kC244⟩

end KSums
