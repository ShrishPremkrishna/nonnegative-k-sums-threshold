import KSums.DataC11

/-! # Kernel checks of table C11: rows from 0, 12 of them -/

namespace KSums

theorem rowsC111 : tabC11.rows 0 12 = true := by decide +kernel

end KSums
