import KSums.DataC20

/-! # Kernel checks of table C20: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC20 : Nat.ble (2 * tabC20.p₂) SS = true := by decide +kernel
theorem smallC20 : tabC20.small = true := by decide +kernel
theorem bdcheckC20 : bdC20.check tabC20.g tabC20.p₁ tabC20.p₂ = true := by decide +kernel
theorem sinerrC20 : Nat.ble (bdC20.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC20.et = true := by decide +kernel
theorem lenC20 : Nat.ble tabC20.W.length (tabC20.K + 1) = true := by decide +kernel
theorem cantC20 : cantRow tabC20.g tabC20.p₂ (nth tabC20.b 0) = true := by decide +kernel
theorem posC20 : Nat.blt 0 (nthB (bdC20.f * tabC20.g.G) brC20 0).m = true := by decide +kernel
theorem fitsC20 : bdC20.fits tabC20.g brC20 117 10 tabC20.h tabC20.bi = true := by decide +kernel
theorem baserowsC20 : bdC20.rows tabC20.g tabC20.p₂ brC20 tabC20.b 0 10 = true := by decide +kernel

end KSums
