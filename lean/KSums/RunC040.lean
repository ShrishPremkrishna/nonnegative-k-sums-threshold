import KSums.DataC04

/-! # Kernel checks of table C04: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC04 : Nat.ble (2 * tabC04.p₂) SS = true := by decide +kernel
theorem smallC04 : tabC04.small = true := by decide +kernel
theorem bdcheckC04 : bdC04.check tabC04.g tabC04.p₁ tabC04.p₂ = true := by decide +kernel
theorem sinerrC04 : Nat.ble (bdC04.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC04.et = true := by decide +kernel
theorem lenC04 : Nat.ble tabC04.W.length (tabC04.K + 1) = true := by decide +kernel
theorem cantC04 : cantRow tabC04.g tabC04.p₂ (nth tabC04.b 0) = true := by decide +kernel
theorem posC04 : Nat.blt 0 (nthB (bdC04.f * tabC04.g.G) brC04 0).m = true := by decide +kernel
theorem fitsC04 : bdC04.fits tabC04.g brC04 117 10 tabC04.h tabC04.bi = true := by decide +kernel
theorem baserowsC04 : bdC04.rows tabC04.g tabC04.p₂ brC04 tabC04.b 0 10 = true := by decide +kernel

end KSums
