import KSums.DataC22

/-! # Kernel checks of table C22: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC22 : Nat.ble (2 * tabC22.p₂) SS = true := by decide +kernel
theorem smallC22 : tabC22.small = true := by decide +kernel
theorem bdcheckC22 : bdC22.check tabC22.g tabC22.p₁ tabC22.p₂ = true := by decide +kernel
theorem sinerrC22 : Nat.ble (bdC22.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC22.et = true := by decide +kernel
theorem lenC22 : Nat.ble tabC22.W.length (tabC22.K + 1) = true := by decide +kernel
theorem cantC22 : cantRow tabC22.g tabC22.p₂ (nth tabC22.b 0) = true := by decide +kernel
theorem posC22 : Nat.blt 0 (nthB (bdC22.f * tabC22.g.G) brC22 0).m = true := by decide +kernel
theorem fitsC22 : bdC22.fits tabC22.g brC22 117 10 tabC22.h tabC22.bi = true := by decide +kernel
theorem baserowsC22 : bdC22.rows tabC22.g tabC22.p₂ brC22 tabC22.b 0 10 = true := by decide +kernel

end KSums
