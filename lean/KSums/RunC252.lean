import KSums.DataC25

/-! # Kernel checks of table C25: rows from 12, 12 of them -/

namespace KSums

theorem rowsC252 : tabC25.rows 12 12 = true := by decide +kernel

end KSums
