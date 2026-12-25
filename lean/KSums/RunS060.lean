import KSums.DataS06

/-! # Kernel checks of table S06: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS06 : Nat.ble (2 * tabS06.p₂) SS = true := by decide +kernel
theorem smallS06 : tabS06.small = true := by decide +kernel
theorem bdcheckS06 : bdS06.check tabS06.g tabS06.p₁ tabS06.p₂ = true := by decide +kernel
theorem sinerrS06 : Nat.ble (bdS06.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS06.et = true := by decide +kernel
theorem lenS06 : Nat.ble tabS06.W.length (tabS06.K + 1) = true := by decide +kernel
theorem cantS06 : cantRow tabS06.g tabS06.p₂ (nth tabS06.b 0) = true := by decide +kernel
theorem posS06 : Nat.blt 0 (nthB (bdS06.f * tabS06.g.G) brS06 0).m = true := by decide +kernel
theorem fitsS06 : bdS06.fits tabS06.g brS06 59 10 tabS06.h tabS06.bi = true := by decide +kernel
theorem baserowsS06 : bdS06.rows tabS06.g tabS06.p₂ brS06 tabS06.b 0 10 = true := by decide +kernel

end KSums
