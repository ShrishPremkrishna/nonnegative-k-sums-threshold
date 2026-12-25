import KSums.DataS01

/-! # Kernel checks of table S01: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS01 : Nat.ble (2 * tabS01.p₂) SS = true := by decide +kernel
theorem smallS01 : tabS01.small = true := by decide +kernel
theorem bdcheckS01 : bdS01.check tabS01.g tabS01.p₁ tabS01.p₂ = true := by decide +kernel
theorem sinerrS01 : Nat.ble (bdS01.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS01.et = true := by decide +kernel
theorem lenS01 : Nat.ble tabS01.W.length (tabS01.K + 1) = true := by decide +kernel
theorem cantS01 : cantRow tabS01.g tabS01.p₂ (nth tabS01.b 0) = true := by decide +kernel
theorem posS01 : Nat.blt 0 (nthB (bdS01.f * tabS01.g.G) brS01 0).m = true := by decide +kernel
theorem fitsS01 : bdS01.fits tabS01.g brS01 59 10 tabS01.h tabS01.bi = true := by decide +kernel
theorem baserowsS01 : bdS01.rows tabS01.g tabS01.p₂ brS01 tabS01.b 0 10 = true := by decide +kernel

end KSums
