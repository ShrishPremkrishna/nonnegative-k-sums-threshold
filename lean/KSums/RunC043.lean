import KSums.DataC04

/-! # Kernel checks of table C04: rows from 40, 20 of them -/

namespace KSums

theorem rowsC043 : tabC04.rows 40 20 = true := by decide +kernel

end KSums
