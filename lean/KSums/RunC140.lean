import KSums.DataC14

/-! # Kernel checks of table C14: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC14 : Nat.ble (2 * tabC14.p₂) SS = true := by decide +kernel
theorem smallC14 : tabC14.small = true := by decide +kernel
theorem bdcheckC14 : bdC14.check tabC14.g tabC14.p₁ tabC14.p₂ = true := by decide +kernel
theorem sinerrC14 : Nat.ble (bdC14.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC14.et = true := by decide +kernel
theorem lenC14 : Nat.ble tabC14.W.length (tabC14.K + 1) = true := by decide +kernel
theorem cantC14 : cantRow tabC14.g tabC14.p₂ (nth tabC14.b 0) = true := by decide +kernel
theorem posC14 : Nat.blt 0 (nthB (bdC14.f * tabC14.g.G) brC14 0).m = true := by decide +kernel
theorem fitsC14 : bdC14.fits tabC14.g brC14 117 10 tabC14.h tabC14.bi = true := by decide +kernel
theorem baserowsC14 : bdC14.rows tabC14.g tabC14.p₂ brC14 tabC14.b 0 10 = true := by decide +kernel

end KSums
