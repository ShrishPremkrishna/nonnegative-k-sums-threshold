import KSums.DataC16

/-! # Kernel checks of table C16: rows from 24, 12 of them -/

namespace KSums

theorem rowsC163 : tabC16.rows 24 12 = true := by decide +kernel

end KSums
