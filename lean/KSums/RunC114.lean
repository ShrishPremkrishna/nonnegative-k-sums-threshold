import KSums.DataC11

/-! # Kernel checks of table C11: rows from 36, 12 of them -/

namespace KSums

theorem rowsC114 : tabC11.rows 36 12 = true := by decide +kernel

end KSums
