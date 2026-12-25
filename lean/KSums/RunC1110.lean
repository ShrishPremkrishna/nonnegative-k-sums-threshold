import KSums.DataC11

/-! # Kernel checks of table C11: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1110 : tabC11.rows 108 9 = true := by decide +kernel

end KSums
