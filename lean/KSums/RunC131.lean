import KSums.DataC13

/-! # Kernel checks of table C13: rows from 0, 12 of them -/

namespace KSums

theorem rowsC131 : tabC13.rows 0 12 = true := by decide +kernel

end KSums
