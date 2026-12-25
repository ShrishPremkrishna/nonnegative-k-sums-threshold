import KSums.DataC13

/-! # Kernel checks of table C13: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC13 : Nat.ble (2 * tabC13.p₂) SS = true := by decide +kernel
theorem smallC13 : tabC13.small = true := by decide +kernel
theorem bdcheckC13 : bdC13.check tabC13.g tabC13.p₁ tabC13.p₂ = true := by decide +kernel
theorem sinerrC13 : Nat.ble (bdC13.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC13.et = true := by decide +kernel
theorem lenC13 : Nat.ble tabC13.W.length (tabC13.K + 1) = true := by decide +kernel
theorem cantC13 : cantRow tabC13.g tabC13.p₂ (nth tabC13.b 0) = true := by decide +kernel
theorem posC13 : Nat.blt 0 (nthB (bdC13.f * tabC13.g.G) brC13 0).m = true := by decide +kernel
theorem fitsC13 : bdC13.fits tabC13.g brC13 117 10 tabC13.h tabC13.bi = true := by decide +kernel
theorem baserowsC13 : bdC13.rows tabC13.g tabC13.p₂ brC13 tabC13.b 0 10 = true := by decide +kernel

end KSums
