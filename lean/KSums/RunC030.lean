import KSums.DataC03

/-! # Kernel checks of table C03: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC03 : Nat.ble (2 * tabC03.p₂) SS = true := by decide +kernel
theorem smallC03 : tabC03.small = true := by decide +kernel
theorem bdcheckC03 : bdC03.check tabC03.g tabC03.p₁ tabC03.p₂ = true := by decide +kernel
theorem sinerrC03 : Nat.ble (bdC03.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC03.et = true := by decide +kernel
theorem lenC03 : Nat.ble tabC03.W.length (tabC03.K + 1) = true := by decide +kernel
theorem cantC03 : cantRow tabC03.g tabC03.p₂ (nth tabC03.b 0) = true := by decide +kernel
theorem posC03 : Nat.blt 0 (nthB (bdC03.f * tabC03.g.G) brC03 0).m = true := by decide +kernel
theorem fitsC03 : bdC03.fits tabC03.g brC03 117 10 tabC03.h tabC03.bi = true := by decide +kernel
theorem baserowsC03 : bdC03.rows tabC03.g tabC03.p₂ brC03 tabC03.b 0 10 = true := by decide +kernel

end KSums
