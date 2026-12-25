import KSums.DataC04

/-! # Kernel checks of table C04: rows from 20, 20 of them -/

namespace KSums

theorem rowsC042 : tabC04.rows 20 20 = true := by decide +kernel

end KSums
