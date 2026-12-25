import KSums.DataC13

/-! # Kernel checks of table C13: rows from 12, 12 of them -/

namespace KSums

theorem rowsC132 : tabC13.rows 12 12 = true := by decide +kernel

end KSums
