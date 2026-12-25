import KSums.DataC25

/-! # Kernel checks of table C25: rows from 60, 12 of them -/

namespace KSums

theorem rowsC256 : tabC25.rows 60 12 = true := by decide +kernel

end KSums
