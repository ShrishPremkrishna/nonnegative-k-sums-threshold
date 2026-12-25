import KSums.DataS04

/-! # Kernel checks of table S04: rows from 0, 20 of them -/

namespace KSums

theorem rowsS041 : tabS04.rows 0 20 = true := by decide +kernel

end KSums
