import KSums.DataC21

/-! # Kernel checks of table C21: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC21 : Nat.ble (2 * tabC21.p₂) SS = true := by decide +kernel
theorem smallC21 : tabC21.small = true := by decide +kernel
theorem bdcheckC21 : bdC21.check tabC21.g tabC21.p₁ tabC21.p₂ = true := by decide +kernel
theorem sinerrC21 : Nat.ble (bdC21.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC21.et = true := by decide +kernel
theorem lenC21 : Nat.ble tabC21.W.length (tabC21.K + 1) = true := by decide +kernel
theorem cantC21 : cantRow tabC21.g tabC21.p₂ (nth tabC21.b 0) = true := by decide +kernel
theorem posC21 : Nat.blt 0 (nthB (bdC21.f * tabC21.g.G) brC21 0).m = true := by decide +kernel
theorem fitsC21 : bdC21.fits tabC21.g brC21 117 10 tabC21.h tabC21.bi = true := by decide +kernel
theorem baserowsC21 : bdC21.rows tabC21.g tabC21.p₂ brC21 tabC21.b 0 10 = true := by decide +kernel

end KSums
