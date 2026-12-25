import KSums.DataC17

/-! # Kernel checks of table C17: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1710 : tabC17.rows 108 9 = true := by decide +kernel

end KSums
