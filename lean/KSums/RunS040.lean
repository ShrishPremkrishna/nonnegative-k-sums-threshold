import KSums.DataS04

/-! # Kernel checks of table S04: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS04 : Nat.ble (2 * tabS04.p₂) SS = true := by decide +kernel
theorem smallS04 : tabS04.small = true := by decide +kernel
theorem bdcheckS04 : bdS04.check tabS04.g tabS04.p₁ tabS04.p₂ = true := by decide +kernel
theorem sinerrS04 : Nat.ble (bdS04.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS04.et = true := by decide +kernel
theorem lenS04 : Nat.ble tabS04.W.length (tabS04.K + 1) = true := by decide +kernel
theorem cantS04 : cantRow tabS04.g tabS04.p₂ (nth tabS04.b 0) = true := by decide +kernel
theorem posS04 : Nat.blt 0 (nthB (bdS04.f * tabS04.g.G) brS04 0).m = true := by decide +kernel
theorem fitsS04 : bdS04.fits tabS04.g brS04 59 10 tabS04.h tabS04.bi = true := by decide +kernel
theorem baserowsS04 : bdS04.rows tabS04.g tabS04.p₂ brS04 tabS04.b 0 10 = true := by decide +kernel

end KSums
