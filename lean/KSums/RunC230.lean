import KSums.DataC23

/-! # Kernel checks of table C23: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC23 : Nat.ble (2 * tabC23.p₂) SS = true := by decide +kernel
theorem smallC23 : tabC23.small = true := by decide +kernel
theorem bdcheckC23 : bdC23.check tabC23.g tabC23.p₁ tabC23.p₂ = true := by decide +kernel
theorem sinerrC23 : Nat.ble (bdC23.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC23.et = true := by decide +kernel
theorem lenC23 : Nat.ble tabC23.W.length (tabC23.K + 1) = true := by decide +kernel
theorem cantC23 : cantRow tabC23.g tabC23.p₂ (nth tabC23.b 0) = true := by decide +kernel
theorem posC23 : Nat.blt 0 (nthB (bdC23.f * tabC23.g.G) brC23 0).m = true := by decide +kernel
theorem fitsC23 : bdC23.fits tabC23.g brC23 117 10 tabC23.h tabC23.bi = true := by decide +kernel
theorem baserowsC23 : bdC23.rows tabC23.g tabC23.p₂ brC23 tabC23.b 0 10 = true := by decide +kernel

end KSums
