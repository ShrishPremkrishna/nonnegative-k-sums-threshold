import KSums.DataC17

/-! # Kernel checks of table C17: rows from 48, 12 of them -/

namespace KSums

theorem rowsC175 : tabC17.rows 48 12 = true := by decide +kernel

end KSums
