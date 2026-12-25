import KSums.DataC17

/-! # Kernel checks of table C17: rows from 96, 12 of them -/

namespace KSums

theorem rowsC179 : tabC17.rows 96 12 = true := by decide +kernel

end KSums
