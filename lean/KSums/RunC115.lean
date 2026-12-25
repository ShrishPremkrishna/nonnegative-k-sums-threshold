import KSums.DataC11

/-! # Kernel checks of table C11: rows from 48, 12 of them -/

namespace KSums

theorem rowsC115 : tabC11.rows 48 12 = true := by decide +kernel

end KSums
