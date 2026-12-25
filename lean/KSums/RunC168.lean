import KSums.DataC16

/-! # Kernel checks of table C16: rows from 84, 12 of them -/

namespace KSums

theorem rowsC168 : tabC16.rows 84 12 = true := by decide +kernel

end KSums
