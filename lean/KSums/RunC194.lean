import KSums.DataC19

/-! # Kernel checks of table C19: rows from 36, 12 of them -/

namespace KSums

theorem rowsC194 : tabC19.rows 36 12 = true := by decide +kernel

end KSums
