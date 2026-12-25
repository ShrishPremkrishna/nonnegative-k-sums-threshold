import KSums.DataC17

/-! # Kernel checks of table C17: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC17 : Nat.ble (2 * tabC17.p₂) SS = true := by decide +kernel
theorem smallC17 : tabC17.small = true := by decide +kernel
theorem bdcheckC17 : bdC17.check tabC17.g tabC17.p₁ tabC17.p₂ = true := by decide +kernel
theorem sinerrC17 : Nat.ble (bdC17.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC17.et = true := by decide +kernel
theorem lenC17 : Nat.ble tabC17.W.length (tabC17.K + 1) = true := by decide +kernel
theorem cantC17 : cantRow tabC17.g tabC17.p₂ (nth tabC17.b 0) = true := by decide +kernel
theorem posC17 : Nat.blt 0 (nthB (bdC17.f * tabC17.g.G) brC17 0).m = true := by decide +kernel
theorem fitsC17 : bdC17.fits tabC17.g brC17 117 10 tabC17.h tabC17.bi = true := by decide +kernel
theorem baserowsC17 : bdC17.rows tabC17.g tabC17.p₂ brC17 tabC17.b 0 10 = true := by decide +kernel

end KSums
