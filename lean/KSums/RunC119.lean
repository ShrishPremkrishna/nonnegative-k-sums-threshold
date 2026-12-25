import KSums.DataC11

/-! # Kernel checks of table C11: rows from 96, 12 of them -/

namespace KSums

theorem rowsC119 : tabC11.rows 96 12 = true := by decide +kernel

end KSums
