import KSums.DataC16

/-! # Kernel checks of table C16: rows from 72, 12 of them -/

namespace KSums

theorem rowsC167 : tabC16.rows 72 12 = true := by decide +kernel

end KSums
