import KSums.DataC15

/-! # Kernel checks of table C15: rows from 36, 12 of them -/

namespace KSums

theorem rowsC154 : tabC15.rows 36 12 = true := by decide +kernel

end KSums
