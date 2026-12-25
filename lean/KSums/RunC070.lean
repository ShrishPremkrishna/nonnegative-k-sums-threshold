import KSums.DataC07

/-! # Kernel checks of table C07: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC07 : Nat.ble (2 * tabC07.p₂) SS = true := by decide +kernel
theorem smallC07 : tabC07.small = true := by decide +kernel
theorem bdcheckC07 : bdC07.check tabC07.g tabC07.p₁ tabC07.p₂ = true := by decide +kernel
theorem sinerrC07 : Nat.ble (bdC07.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC07.et = true := by decide +kernel
theorem lenC07 : Nat.ble tabC07.W.length (tabC07.K + 1) = true := by decide +kernel
theorem cantC07 : cantRow tabC07.g tabC07.p₂ (nth tabC07.b 0) = true := by decide +kernel
theorem posC07 : Nat.blt 0 (nthB (bdC07.f * tabC07.g.G) brC07 0).m = true := by decide +kernel
theorem fitsC07 : bdC07.fits tabC07.g brC07 117 10 tabC07.h tabC07.bi = true := by decide +kernel
theorem baserowsC07 : bdC07.rows tabC07.g tabC07.p₂ brC07 tabC07.b 0 10 = true := by decide +kernel

end KSums
