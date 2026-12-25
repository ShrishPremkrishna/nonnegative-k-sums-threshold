import KSums.DataC01

/-! # Kernel checks of table C01: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC01 : Nat.ble (2 * tabC01.p₂) SS = true := by decide +kernel
theorem smallC01 : tabC01.small = true := by decide +kernel
theorem bdcheckC01 : bdC01.check tabC01.g tabC01.p₁ tabC01.p₂ = true := by decide +kernel
theorem sinerrC01 : Nat.ble (bdC01.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC01.et = true := by decide +kernel
theorem lenC01 : Nat.ble tabC01.W.length (tabC01.K + 1) = true := by decide +kernel
theorem cantC01 : cantRow tabC01.g tabC01.p₂ (nth tabC01.b 0) = true := by decide +kernel
theorem posC01 : Nat.blt 0 (nthB (bdC01.f * tabC01.g.G) brC01 0).m = true := by decide +kernel
theorem fitsC01 : bdC01.fits tabC01.g brC01 117 10 tabC01.h tabC01.bi = true := by decide +kernel
theorem baserowsC01 : bdC01.rows tabC01.g tabC01.p₂ brC01 tabC01.b 0 10 = true := by decide +kernel

end KSums
