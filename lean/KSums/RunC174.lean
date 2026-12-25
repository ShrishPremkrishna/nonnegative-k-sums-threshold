import KSums.DataC17

/-! # Kernel checks of table C17: rows from 36, 12 of them -/

namespace KSums

theorem rowsC174 : tabC17.rows 36 12 = true := by decide +kernel

end KSums
