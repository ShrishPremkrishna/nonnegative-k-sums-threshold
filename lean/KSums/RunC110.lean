import KSums.DataC11

/-! # Kernel checks of table C11: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC11 : Nat.ble (2 * tabC11.p₂) SS = true := by decide +kernel
theorem smallC11 : tabC11.small = true := by decide +kernel
theorem bdcheckC11 : bdC11.check tabC11.g tabC11.p₁ tabC11.p₂ = true := by decide +kernel
theorem sinerrC11 : Nat.ble (bdC11.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC11.et = true := by decide +kernel
theorem lenC11 : Nat.ble tabC11.W.length (tabC11.K + 1) = true := by decide +kernel
theorem cantC11 : cantRow tabC11.g tabC11.p₂ (nth tabC11.b 0) = true := by decide +kernel
theorem posC11 : Nat.blt 0 (nthB (bdC11.f * tabC11.g.G) brC11 0).m = true := by decide +kernel
theorem fitsC11 : bdC11.fits tabC11.g brC11 117 10 tabC11.h tabC11.bi = true := by decide +kernel
theorem baserowsC11 : bdC11.rows tabC11.g tabC11.p₂ brC11 tabC11.b 0 10 = true := by decide +kernel

end KSums
