import KSums.DataC17

/-! # Kernel checks of table C17: rows from 12, 12 of them -/

namespace KSums

theorem rowsC172 : tabC17.rows 12 12 = true := by decide +kernel

end KSums
