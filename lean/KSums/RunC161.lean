import KSums.DataC16

/-! # Kernel checks of table C16: rows from 0, 12 of them -/

namespace KSums

theorem rowsC161 : tabC16.rows 0 12 = true := by decide +kernel

end KSums
