import KSums.DataC04

/-! # Kernel checks of table C04: rows from 100, 17 of them -/

namespace KSums

theorem rowsC046 : tabC04.rows 100 17 = true := by decide +kernel

end KSums
