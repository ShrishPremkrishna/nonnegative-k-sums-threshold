import KSums.DataC25

/-! # Kernel checks of table C25: rows from 108, 9 of them -/

namespace KSums

theorem rowsC2510 : tabC25.rows 108 9 = true := by decide +kernel

end KSums
