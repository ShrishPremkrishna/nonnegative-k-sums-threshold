import KSums.DataC11

/-! # Kernel checks of table C11: rows from 24, 12 of them -/

namespace KSums

theorem rowsC113 : tabC11.rows 24 12 = true := by decide +kernel

end KSums
