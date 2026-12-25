import KSums.DataC15

/-! # Kernel checks of table C15: rows from 72, 12 of them -/

namespace KSums

theorem rowsC157 : tabC15.rows 72 12 = true := by decide +kernel

end KSums
