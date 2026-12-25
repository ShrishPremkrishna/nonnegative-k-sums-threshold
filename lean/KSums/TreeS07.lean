import KSums.TieSound
import KSums.TreeText
import KSums.DataS07

/-! # The search tree of box S07, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scS07 : SC := ⟨tabS07.g, tabS07.p₁, tabS07.p₂, tabS07.h, tabS07.W, 15728, 0, 0⟩

noncomputable def tS070 : Tr := tree% "t t t t t t l 1 0 0 1465993134080 0 t l 1 0 0 1196987252736 1466026688512 r 1099511627776 824633720832 l 1 0 0 1465993134080 0 l 1 0 0 1465993134080 0 l 1 0 11 1036613844992 1197020807168 l 1 0 5 732996567040 1036630622208 l 1 0 17 518306922496 733013344256 l 1 0 26 366498283520 518315311104 l 1 0 33 259153461248 366506672128 l 1 0 40 183249141760 259157655552"
theorem cS070 : scS07.runT [] [] tS070 (root true 36) = true := by decide +kernel

noncomputable def tS071 : Tr := tree% "t t t t t t l 1 0 0 1465993134080 0 t l 1 0 0 1196987252736 1466026688512 r 1099511627776 824633720832 l 1 0 0 1465993134080 0 t l 1 0 0 2073227689984 0 l 1 0 0 1465993134080 2073261244416 l 1 0 11 1036613844992 1197020807168 l 1 0 5 732996567040 1036630622208 l 1 0 17 518306922496 733013344256 l 1 0 26 366498283520 518315311104 l 1 0 33 259153461248 366506672128 l 1 0 40 183249141760 259157655552"
theorem cS071 : scS07.runT [] [] tS071 (root false 36) = true := by decide +kernel

theorem hS07 : nth scS07.h 0 = 0 := by decide +kernel

theorem topS07 : scS07.top 36 46 = true := by decide +kernel

theorem kS070 : scS07.Cl (root true 36) := SC.runT_ok hS07 (by simp) (by simp) cS070
theorem kS071 : scS07.Cl (root false 36) := SC.runT_ok hS07 (by simp) (by simp) cS071

/-- The two first nodes of box S07. -/
theorem searchS07 : scS07.Cl (root true 36) ∧ scS07.Cl (root false 36) := ⟨kS070, kS071⟩

end KSums
