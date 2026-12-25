import KSums.DataC11

/-! # Kernel checks of table C11: rows from 60, 12 of them -/

namespace KSums

theorem rowsC116 : tabC11.rows 60 12 = true := by decide +kernel

end KSums
