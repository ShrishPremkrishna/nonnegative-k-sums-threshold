import KSums.DataC17

/-! # Kernel checks of table C17: rows from 24, 12 of them -/

namespace KSums

theorem rowsC173 : tabC17.rows 24 12 = true := by decide +kernel

end KSums
