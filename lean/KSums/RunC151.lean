import KSums.DataC15

/-! # Kernel checks of table C15: rows from 0, 12 of them -/

namespace KSums

theorem rowsC151 : tabC15.rows 0 12 = true := by decide +kernel

end KSums
