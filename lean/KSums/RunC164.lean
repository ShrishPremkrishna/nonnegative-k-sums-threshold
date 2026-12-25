import KSums.DataC16

/-! # Kernel checks of table C16: rows from 36, 12 of them -/

namespace KSums

theorem rowsC164 : tabC16.rows 36 12 = true := by decide +kernel

end KSums
