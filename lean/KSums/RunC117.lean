import KSums.DataC11

/-! # Kernel checks of table C11: rows from 72, 12 of them -/

namespace KSums

theorem rowsC117 : tabC11.rows 72 12 = true := by decide +kernel

end KSums
