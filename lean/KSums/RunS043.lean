import KSums.DataS04

/-! # Kernel checks of table S04: rows from 40, 19 of them -/

namespace KSums

theorem rowsS043 : tabS04.rows 40 19 = true := by decide +kernel

end KSums
