import KSums.DataC25

/-! # Kernel checks of table C25: rows from 0, 12 of them -/

namespace KSums

theorem rowsC251 : tabC25.rows 0 12 = true := by decide +kernel

end KSums
