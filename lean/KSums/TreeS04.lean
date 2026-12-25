import KSums.TieSound
import KSums.TreeText
import KSums.DataS04

/-! # The search tree of box S04, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scS04 : SC := ⟨tabS04.g, tabS04.p₁, tabS04.p₂, tabS04.h, tabS04.W, 16384, 0, 0⟩

noncomputable def tS040 : Tr := tree% "t t t t t t l 1 0 0 1465993134080 0 t l 1 0 0 1196987252736 1466026688512 r 1099511627776 824633720832 l 1 0 0 1465993134080 0 l 1 0 0 1465993134080 0 l 1 0 11 1036613844992 1197020807168 t l 1 0 5 846393769984 1036630622208 l 1 0 13 732996567040 846410547200 t l 1 0 17 598493626368 733013344256 l 1 0 23 518306922496 598510403584 t l 1 0 26 423196884992 518315311104 l 1 0 31 366498283520 423205273600 t l 1 0 33 299246813184 366506672128 l 1 0 37 259153461248 299255201792 l 1 0 40 183249141760 259157655552"
theorem cS040 : scS04.runT [] [] tS040 (root true 36) = true := by decide +kernel

noncomputable def tS041 : Tr := tree% "t t t t t t l 1 0 0 1465993134080 0 t l 1 0 0 1196987252736 1466026688512 r 1099511627776 824633720832 l 1 0 0 1465993134080 0 l 1 0 0 1465993134080 0 l 1 0 11 1036613844992 1197020807168 t l 1 0 5 846393769984 1036630622208 l 1 0 13 732996567040 846410547200 t l 1 0 17 598493626368 733013344256 l 1 0 23 518306922496 598510403584 l 1 0 26 366498283520 518315311104 t l 1 0 33 299246813184 366506672128 l 1 0 37 259153461248 299255201792 l 1 0 40 183249141760 259157655552"
theorem cS041 : scS04.runT [] [] tS041 (root false 36) = true := by decide +kernel

theorem hS04 : nth scS04.h 0 = 0 := by decide +kernel

theorem topS04 : scS04.top 36 46 = true := by decide +kernel

theorem kS040 : scS04.Cl (root true 36) := SC.runT_ok hS04 (by simp) (by simp) cS040
theorem kS041 : scS04.Cl (root false 36) := SC.runT_ok hS04 (by simp) (by simp) cS041

/-- The two first nodes of box S04. -/
theorem searchS04 : scS04.Cl (root true 36) ∧ scS04.Cl (root false 36) := ⟨kS040, kS041⟩

end KSums
