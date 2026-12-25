import KSums.DataC25

/-! # Kernel checks of table C25: rows from 24, 12 of them -/

namespace KSums

theorem rowsC253 : tabC25.rows 24 12 = true := by decide +kernel

end KSums
