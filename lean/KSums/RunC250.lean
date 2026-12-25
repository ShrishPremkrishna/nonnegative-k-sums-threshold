import KSums.DataC25

/-! # Kernel checks of table C25: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC25 : Nat.ble (2 * tabC25.p₂) SS = true := by decide +kernel
theorem smallC25 : tabC25.small = true := by decide +kernel
theorem bdcheckC25 : bdC25.check tabC25.g tabC25.p₁ tabC25.p₂ = true := by decide +kernel
theorem sinerrC25 : Nat.ble (bdC25.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC25.et = true := by decide +kernel
theorem lenC25 : Nat.ble tabC25.W.length (tabC25.K + 1) = true := by decide +kernel
theorem cantC25 : cantRow tabC25.g tabC25.p₂ (nth tabC25.b 0) = true := by decide +kernel
theorem posC25 : Nat.blt 0 (nthB (bdC25.f * tabC25.g.G) brC25 0).m = true := by decide +kernel
theorem fitsC25 : bdC25.fits tabC25.g brC25 117 10 tabC25.h tabC25.bi = true := by decide +kernel
theorem baserowsC25 : bdC25.rows tabC25.g tabC25.p₂ brC25 tabC25.b 0 10 = true := by decide +kernel

end KSums
