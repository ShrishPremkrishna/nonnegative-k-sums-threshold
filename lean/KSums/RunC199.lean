import KSums.DataC19

/-! # Kernel checks of table C19: rows from 96, 12 of them -/

namespace KSums

theorem rowsC199 : tabC19.rows 96 12 = true := by decide +kernel

end KSums
