import KSums.DataC19

/-! # Kernel checks of table C19: rows from 24, 12 of them -/

namespace KSums

theorem rowsC193 : tabC19.rows 24 12 = true := by decide +kernel

end KSums
