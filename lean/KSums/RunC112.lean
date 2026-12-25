import KSums.DataC11

/-! # Kernel checks of table C11: rows from 12, 12 of them -/

namespace KSums

theorem rowsC112 : tabC11.rows 12 12 = true := by decide +kernel

end KSums
