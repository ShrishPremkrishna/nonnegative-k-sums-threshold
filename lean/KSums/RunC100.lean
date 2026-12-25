import KSums.DataC10

/-! # Kernel checks of table C10: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC10 : Nat.ble (2 * tabC10.p₂) SS = true := by decide +kernel
theorem smallC10 : tabC10.small = true := by decide +kernel
theorem bdcheckC10 : bdC10.check tabC10.g tabC10.p₁ tabC10.p₂ = true := by decide +kernel
theorem sinerrC10 : Nat.ble (bdC10.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC10.et = true := by decide +kernel
theorem lenC10 : Nat.ble tabC10.W.length (tabC10.K + 1) = true := by decide +kernel
theorem cantC10 : cantRow tabC10.g tabC10.p₂ (nth tabC10.b 0) = true := by decide +kernel
theorem posC10 : Nat.blt 0 (nthB (bdC10.f * tabC10.g.G) brC10 0).m = true := by decide +kernel
theorem fitsC10 : bdC10.fits tabC10.g brC10 117 10 tabC10.h tabC10.bi = true := by decide +kernel
theorem baserowsC10 : bdC10.rows tabC10.g tabC10.p₂ brC10 tabC10.b 0 10 = true := by decide +kernel

end KSums
