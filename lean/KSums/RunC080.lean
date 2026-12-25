import KSums.DataC08

/-! # Kernel checks of table C08: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC08 : Nat.ble (2 * tabC08.p₂) SS = true := by decide +kernel
theorem smallC08 : tabC08.small = true := by decide +kernel
theorem bdcheckC08 : bdC08.check tabC08.g tabC08.p₁ tabC08.p₂ = true := by decide +kernel
theorem sinerrC08 : Nat.ble (bdC08.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC08.et = true := by decide +kernel
theorem lenC08 : Nat.ble tabC08.W.length (tabC08.K + 1) = true := by decide +kernel
theorem cantC08 : cantRow tabC08.g tabC08.p₂ (nth tabC08.b 0) = true := by decide +kernel
theorem posC08 : Nat.blt 0 (nthB (bdC08.f * tabC08.g.G) brC08 0).m = true := by decide +kernel
theorem fitsC08 : bdC08.fits tabC08.g brC08 117 10 tabC08.h tabC08.bi = true := by decide +kernel
theorem baserowsC08 : bdC08.rows tabC08.g tabC08.p₂ brC08 tabC08.b 0 10 = true := by decide +kernel

end KSums
