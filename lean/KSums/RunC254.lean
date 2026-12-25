import KSums.DataC25

/-! # Kernel checks of table C25: rows from 36, 12 of them -/

namespace KSums

theorem rowsC254 : tabC25.rows 36 12 = true := by decide +kernel

end KSums
