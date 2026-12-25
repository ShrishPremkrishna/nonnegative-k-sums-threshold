import KSums.DataC06

/-! # Kernel checks of table C06: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC06 : Nat.ble (2 * tabC06.p₂) SS = true := by decide +kernel
theorem smallC06 : tabC06.small = true := by decide +kernel
theorem bdcheckC06 : bdC06.check tabC06.g tabC06.p₁ tabC06.p₂ = true := by decide +kernel
theorem sinerrC06 : Nat.ble (bdC06.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC06.et = true := by decide +kernel
theorem lenC06 : Nat.ble tabC06.W.length (tabC06.K + 1) = true := by decide +kernel
theorem cantC06 : cantRow tabC06.g tabC06.p₂ (nth tabC06.b 0) = true := by decide +kernel
theorem posC06 : Nat.blt 0 (nthB (bdC06.f * tabC06.g.G) brC06 0).m = true := by decide +kernel
theorem fitsC06 : bdC06.fits tabC06.g brC06 117 10 tabC06.h tabC06.bi = true := by decide +kernel
theorem baserowsC06 : bdC06.rows tabC06.g tabC06.p₂ brC06 tabC06.b 0 10 = true := by decide +kernel

end KSums
