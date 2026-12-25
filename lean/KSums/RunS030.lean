import KSums.DataS03

/-! # Kernel checks of table S03: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS03 : Nat.ble (2 * tabS03.p₂) SS = true := by decide +kernel
theorem smallS03 : tabS03.small = true := by decide +kernel
theorem bdcheckS03 : bdS03.check tabS03.g tabS03.p₁ tabS03.p₂ = true := by decide +kernel
theorem sinerrS03 : Nat.ble (bdS03.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS03.et = true := by decide +kernel
theorem lenS03 : Nat.ble tabS03.W.length (tabS03.K + 1) = true := by decide +kernel
theorem cantS03 : cantRow tabS03.g tabS03.p₂ (nth tabS03.b 0) = true := by decide +kernel
theorem posS03 : Nat.blt 0 (nthB (bdS03.f * tabS03.g.G) brS03 0).m = true := by decide +kernel
theorem fitsS03 : bdS03.fits tabS03.g brS03 59 10 tabS03.h tabS03.bi = true := by decide +kernel
theorem baserowsS03 : bdS03.rows tabS03.g tabS03.p₂ brS03 tabS03.b 0 10 = true := by decide +kernel

end KSums
