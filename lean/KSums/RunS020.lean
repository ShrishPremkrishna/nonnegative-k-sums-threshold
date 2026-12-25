import KSums.DataS02

/-! # Kernel checks of table S02: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS02 : Nat.ble (2 * tabS02.p₂) SS = true := by decide +kernel
theorem smallS02 : tabS02.small = true := by decide +kernel
theorem bdcheckS02 : bdS02.check tabS02.g tabS02.p₁ tabS02.p₂ = true := by decide +kernel
theorem sinerrS02 : Nat.ble (bdS02.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS02.et = true := by decide +kernel
theorem lenS02 : Nat.ble tabS02.W.length (tabS02.K + 1) = true := by decide +kernel
theorem cantS02 : cantRow tabS02.g tabS02.p₂ (nth tabS02.b 0) = true := by decide +kernel
theorem posS02 : Nat.blt 0 (nthB (bdS02.f * tabS02.g.G) brS02 0).m = true := by decide +kernel
theorem fitsS02 : bdS02.fits tabS02.g brS02 59 10 tabS02.h tabS02.bi = true := by decide +kernel
theorem baserowsS02 : bdS02.rows tabS02.g tabS02.p₂ brS02 tabS02.b 0 10 = true := by decide +kernel

end KSums
