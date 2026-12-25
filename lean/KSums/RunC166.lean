import KSums.DataC16

/-! # Kernel checks of table C16: rows from 60, 12 of them -/

namespace KSums

theorem rowsC166 : tabC16.rows 60 12 = true := by decide +kernel

end KSums
