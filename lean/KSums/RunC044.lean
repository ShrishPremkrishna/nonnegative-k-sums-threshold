import KSums.DataC04

/-! # Kernel checks of table C04: rows from 60, 20 of them -/

namespace KSums

theorem rowsC044 : tabC04.rows 60 20 = true := by decide +kernel

end KSums
