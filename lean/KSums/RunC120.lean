import KSums.DataC12

/-! # Kernel checks of table C12: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC12 : Nat.ble (2 * tabC12.p₂) SS = true := by decide +kernel
theorem smallC12 : tabC12.small = true := by decide +kernel
theorem bdcheckC12 : bdC12.check tabC12.g tabC12.p₁ tabC12.p₂ = true := by decide +kernel
theorem sinerrC12 : Nat.ble (bdC12.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC12.et = true := by decide +kernel
theorem lenC12 : Nat.ble tabC12.W.length (tabC12.K + 1) = true := by decide +kernel
theorem cantC12 : cantRow tabC12.g tabC12.p₂ (nth tabC12.b 0) = true := by decide +kernel
theorem posC12 : Nat.blt 0 (nthB (bdC12.f * tabC12.g.G) brC12 0).m = true := by decide +kernel
theorem fitsC12 : bdC12.fits tabC12.g brC12 117 10 tabC12.h tabC12.bi = true := by decide +kernel
theorem baserowsC12 : bdC12.rows tabC12.g tabC12.p₂ brC12 tabC12.b 0 10 = true := by decide +kernel

end KSums
