import KSums.DataC19

/-! # Kernel checks of table C19: rows from 72, 12 of them -/

namespace KSums

theorem rowsC197 : tabC19.rows 72 12 = true := by decide +kernel

end KSums
