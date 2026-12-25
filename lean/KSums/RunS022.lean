import KSums.DataS02

/-! # Kernel checks of table S02: rows from 20, 20 of them -/

namespace KSums

theorem rowsS022 : tabS02.rows 20 20 = true := by decide +kernel

end KSums
