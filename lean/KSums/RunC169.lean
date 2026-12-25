import KSums.DataC16

/-! # Kernel checks of table C16: rows from 96, 12 of them -/

namespace KSums

theorem rowsC169 : tabC16.rows 96 12 = true := by decide +kernel

end KSums
