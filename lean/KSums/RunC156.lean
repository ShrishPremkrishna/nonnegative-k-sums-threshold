import KSums.DataC15

/-! # Kernel checks of table C15: rows from 60, 12 of them -/

namespace KSums

theorem rowsC156 : tabC15.rows 60 12 = true := by decide +kernel

end KSums
