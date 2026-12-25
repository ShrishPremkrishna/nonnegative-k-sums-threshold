import KSums.DataC15

/-! # Kernel checks of table C15: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC15 : Nat.ble (2 * tabC15.p₂) SS = true := by decide +kernel
theorem smallC15 : tabC15.small = true := by decide +kernel
theorem bdcheckC15 : bdC15.check tabC15.g tabC15.p₁ tabC15.p₂ = true := by decide +kernel
theorem sinerrC15 : Nat.ble (bdC15.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC15.et = true := by decide +kernel
theorem lenC15 : Nat.ble tabC15.W.length (tabC15.K + 1) = true := by decide +kernel
theorem cantC15 : cantRow tabC15.g tabC15.p₂ (nth tabC15.b 0) = true := by decide +kernel
theorem posC15 : Nat.blt 0 (nthB (bdC15.f * tabC15.g.G) brC15 0).m = true := by decide +kernel
theorem fitsC15 : bdC15.fits tabC15.g brC15 117 10 tabC15.h tabC15.bi = true := by decide +kernel
theorem baserowsC15 : bdC15.rows tabC15.g tabC15.p₂ brC15 tabC15.b 0 10 = true := by decide +kernel

end KSums
