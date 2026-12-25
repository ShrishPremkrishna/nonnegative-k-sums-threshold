import KSums.DataC04

/-! # Kernel checks of table C04: rows from 80, 20 of them -/

namespace KSums

theorem rowsC045 : tabC04.rows 80 20 = true := by decide +kernel

end KSums
