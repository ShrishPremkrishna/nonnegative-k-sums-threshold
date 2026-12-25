import KSums.DataC19

/-! # Kernel checks of table C19: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC19 : Nat.ble (2 * tabC19.p₂) SS = true := by decide +kernel
theorem smallC19 : tabC19.small = true := by decide +kernel
theorem bdcheckC19 : bdC19.check tabC19.g tabC19.p₁ tabC19.p₂ = true := by decide +kernel
theorem sinerrC19 : Nat.ble (bdC19.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC19.et = true := by decide +kernel
theorem lenC19 : Nat.ble tabC19.W.length (tabC19.K + 1) = true := by decide +kernel
theorem cantC19 : cantRow tabC19.g tabC19.p₂ (nth tabC19.b 0) = true := by decide +kernel
theorem posC19 : Nat.blt 0 (nthB (bdC19.f * tabC19.g.G) brC19 0).m = true := by decide +kernel
theorem fitsC19 : bdC19.fits tabC19.g brC19 117 10 tabC19.h tabC19.bi = true := by decide +kernel
theorem baserowsC19 : bdC19.rows tabC19.g tabC19.p₂ brC19 tabC19.b 0 10 = true := by decide +kernel

end KSums
