import KSums.DataC13

/-! # Kernel checks of table C13: rows from 60, 12 of them -/

namespace KSums

theorem rowsC136 : tabC13.rows 60 12 = true := by decide +kernel

end KSums
