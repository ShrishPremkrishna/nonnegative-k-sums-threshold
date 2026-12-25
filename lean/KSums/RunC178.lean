import KSums.DataC17

/-! # Kernel checks of table C17: rows from 84, 12 of them -/

namespace KSums

theorem rowsC178 : tabC17.rows 84 12 = true := by decide +kernel

end KSums
