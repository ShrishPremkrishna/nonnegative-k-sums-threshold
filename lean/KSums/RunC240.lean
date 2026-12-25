import KSums.DataC24

/-! # Kernel checks of table C24: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC24 : Nat.ble (2 * tabC24.p₂) SS = true := by decide +kernel
theorem smallC24 : tabC24.small = true := by decide +kernel
theorem bdcheckC24 : bdC24.check tabC24.g tabC24.p₁ tabC24.p₂ = true := by decide +kernel
theorem sinerrC24 : Nat.ble (bdC24.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC24.et = true := by decide +kernel
theorem lenC24 : Nat.ble tabC24.W.length (tabC24.K + 1) = true := by decide +kernel
theorem cantC24 : cantRow tabC24.g tabC24.p₂ (nth tabC24.b 0) = true := by decide +kernel
theorem posC24 : Nat.blt 0 (nthB (bdC24.f * tabC24.g.G) brC24 0).m = true := by decide +kernel
theorem fitsC24 : bdC24.fits tabC24.g brC24 117 10 tabC24.h tabC24.bi = true := by decide +kernel
theorem baserowsC24 : bdC24.rows tabC24.g tabC24.p₂ brC24 tabC24.b 0 10 = true := by decide +kernel

end KSums
