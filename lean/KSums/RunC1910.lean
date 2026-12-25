import KSums.DataC19

/-! # Kernel checks of table C19: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1910 : tabC19.rows 108 9 = true := by decide +kernel

end KSums
