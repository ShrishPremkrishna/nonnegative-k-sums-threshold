import KSums.DataC17

/-! # Kernel checks of table C17: rows from 60, 12 of them -/

namespace KSums

theorem rowsC176 : tabC17.rows 60 12 = true := by decide +kernel

end KSums
