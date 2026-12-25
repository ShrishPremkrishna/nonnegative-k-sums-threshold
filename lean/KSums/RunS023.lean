import KSums.DataS02

/-! # Kernel checks of table S02: rows from 40, 19 of them -/

namespace KSums

theorem rowsS023 : tabS02.rows 40 19 = true := by decide +kernel

end KSums
