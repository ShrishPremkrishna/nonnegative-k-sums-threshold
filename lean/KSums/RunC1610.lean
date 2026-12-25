import KSums.DataC16

/-! # Kernel checks of table C16: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1610 : tabC16.rows 108 9 = true := by decide +kernel

end KSums
