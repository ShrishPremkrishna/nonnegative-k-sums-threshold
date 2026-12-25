import KSums.DataC16

/-! # Kernel checks of table C16: rows from 12, 12 of them -/

namespace KSums

theorem rowsC162 : tabC16.rows 12 12 = true := by decide +kernel

end KSums
