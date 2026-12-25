import KSums.DataC16

/-! # Kernel checks of table C16: rows from 48, 12 of them -/

namespace KSums

theorem rowsC165 : tabC16.rows 48 12 = true := by decide +kernel

end KSums
