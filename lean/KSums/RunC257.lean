import KSums.DataC25

/-! # Kernel checks of table C25: rows from 72, 12 of them -/

namespace KSums

theorem rowsC257 : tabC25.rows 72 12 = true := by decide +kernel

end KSums
