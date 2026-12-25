import KSums.DataS07

/-! # Kernel checks of table S07: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS07 : Nat.ble (2 * tabS07.p₂) SS = true := by decide +kernel
theorem smallS07 : tabS07.small = true := by decide +kernel
theorem bdcheckS07 : bdS07.check tabS07.g tabS07.p₁ tabS07.p₂ = true := by decide +kernel
theorem sinerrS07 : Nat.ble (bdS07.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS07.et = true := by decide +kernel
theorem lenS07 : Nat.ble tabS07.W.length (tabS07.K + 1) = true := by decide +kernel
theorem cantS07 : cantRow tabS07.g tabS07.p₂ (nth tabS07.b 0) = true := by decide +kernel
theorem posS07 : Nat.blt 0 (nthB (bdS07.f * tabS07.g.G) brS07 0).m = true := by decide +kernel
theorem fitsS07 : bdS07.fits tabS07.g brS07 59 10 tabS07.h tabS07.bi = true := by decide +kernel
theorem baserowsS07 : bdS07.rows tabS07.g tabS07.p₂ brS07 tabS07.b 0 10 = true := by decide +kernel

end KSums
