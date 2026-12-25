import KSums.DataC16

/-! # Kernel checks of table C16: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC16 : Nat.ble (2 * tabC16.p₂) SS = true := by decide +kernel
theorem smallC16 : tabC16.small = true := by decide +kernel
theorem bdcheckC16 : bdC16.check tabC16.g tabC16.p₁ tabC16.p₂ = true := by decide +kernel
theorem sinerrC16 : Nat.ble (bdC16.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC16.et = true := by decide +kernel
theorem lenC16 : Nat.ble tabC16.W.length (tabC16.K + 1) = true := by decide +kernel
theorem cantC16 : cantRow tabC16.g tabC16.p₂ (nth tabC16.b 0) = true := by decide +kernel
theorem posC16 : Nat.blt 0 (nthB (bdC16.f * tabC16.g.G) brC16 0).m = true := by decide +kernel
theorem fitsC16 : bdC16.fits tabC16.g brC16 117 10 tabC16.h tabC16.bi = true := by decide +kernel
theorem baserowsC16 : bdC16.rows tabC16.g tabC16.p₂ brC16 tabC16.b 0 10 = true := by decide +kernel

end KSums
