import KSums.DataC18

/-! # Kernel checks of table C18: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC18 : Nat.ble (2 * tabC18.p₂) SS = true := by decide +kernel
theorem smallC18 : tabC18.small = true := by decide +kernel
theorem bdcheckC18 : bdC18.check tabC18.g tabC18.p₁ tabC18.p₂ = true := by decide +kernel
theorem sinerrC18 : Nat.ble (bdC18.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC18.et = true := by decide +kernel
theorem lenC18 : Nat.ble tabC18.W.length (tabC18.K + 1) = true := by decide +kernel
theorem cantC18 : cantRow tabC18.g tabC18.p₂ (nth tabC18.b 0) = true := by decide +kernel
theorem posC18 : Nat.blt 0 (nthB (bdC18.f * tabC18.g.G) brC18 0).m = true := by decide +kernel
theorem fitsC18 : bdC18.fits tabC18.g brC18 117 10 tabC18.h tabC18.bi = true := by decide +kernel
theorem baserowsC18 : bdC18.rows tabC18.g tabC18.p₂ brC18 tabC18.b 0 10 = true := by decide +kernel

end KSums
