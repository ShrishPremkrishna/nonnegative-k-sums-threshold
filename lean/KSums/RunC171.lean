import KSums.DataC17

/-! # Kernel checks of table C17: rows from 0, 12 of them -/

namespace KSums

theorem rowsC171 : tabC17.rows 0 12 = true := by decide +kernel

end KSums
