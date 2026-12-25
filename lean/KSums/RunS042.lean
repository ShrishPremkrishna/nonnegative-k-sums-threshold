import KSums.DataS04

/-! # Kernel checks of table S04: rows from 20, 20 of them -/

namespace KSums

theorem rowsS042 : tabS04.rows 20 20 = true := by decide +kernel

end KSums
