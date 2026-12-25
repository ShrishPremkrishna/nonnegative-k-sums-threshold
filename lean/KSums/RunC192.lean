import KSums.DataC19

/-! # Kernel checks of table C19: rows from 12, 12 of them -/

namespace KSums

theorem rowsC192 : tabC19.rows 12 12 = true := by decide +kernel

end KSums
