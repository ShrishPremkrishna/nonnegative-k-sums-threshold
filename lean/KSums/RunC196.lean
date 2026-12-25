import KSums.DataC19

/-! # Kernel checks of table C19: rows from 60, 12 of them -/

namespace KSums

theorem rowsC196 : tabC19.rows 60 12 = true := by decide +kernel

end KSums
