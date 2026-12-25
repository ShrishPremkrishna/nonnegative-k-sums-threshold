import KSums.DataS05

/-! # Kernel checks of table S05: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS05 : Nat.ble (2 * tabS05.p₂) SS = true := by decide +kernel
theorem smallS05 : tabS05.small = true := by decide +kernel
theorem bdcheckS05 : bdS05.check tabS05.g tabS05.p₁ tabS05.p₂ = true := by decide +kernel
theorem sinerrS05 : Nat.ble (bdS05.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS05.et = true := by decide +kernel
theorem lenS05 : Nat.ble tabS05.W.length (tabS05.K + 1) = true := by decide +kernel
theorem cantS05 : cantRow tabS05.g tabS05.p₂ (nth tabS05.b 0) = true := by decide +kernel
theorem posS05 : Nat.blt 0 (nthB (bdS05.f * tabS05.g.G) brS05 0).m = true := by decide +kernel
theorem fitsS05 : bdS05.fits tabS05.g brS05 59 10 tabS05.h tabS05.bi = true := by decide +kernel
theorem baserowsS05 : bdS05.rows tabS05.g tabS05.p₂ brS05 tabS05.b 0 10 = true := by decide +kernel

end KSums
