import KSums.DataC17

/-! # Kernel checks of table C17: rows from 72, 12 of them -/

namespace KSums

theorem rowsC177 : tabC17.rows 72 12 = true := by decide +kernel

end KSums
