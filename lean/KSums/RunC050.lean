import KSums.DataC05

/-! # Kernel checks of table C05: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC05 : Nat.ble (2 * tabC05.p₂) SS = true := by decide +kernel
theorem smallC05 : tabC05.small = true := by decide +kernel
theorem bdcheckC05 : bdC05.check tabC05.g tabC05.p₁ tabC05.p₂ = true := by decide +kernel
theorem sinerrC05 : Nat.ble (bdC05.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC05.et = true := by decide +kernel
theorem lenC05 : Nat.ble tabC05.W.length (tabC05.K + 1) = true := by decide +kernel
theorem cantC05 : cantRow tabC05.g tabC05.p₂ (nth tabC05.b 0) = true := by decide +kernel
theorem posC05 : Nat.blt 0 (nthB (bdC05.f * tabC05.g.G) brC05 0).m = true := by decide +kernel
theorem fitsC05 : bdC05.fits tabC05.g brC05 117 10 tabC05.h tabC05.bi = true := by decide +kernel
theorem baserowsC05 : bdC05.rows tabC05.g tabC05.p₂ brC05 tabC05.b 0 10 = true := by decide +kernel

end KSums
