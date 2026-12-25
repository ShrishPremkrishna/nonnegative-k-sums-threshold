import KSums.DataC19

/-! # Kernel checks of table C19: rows from 48, 12 of them -/

namespace KSums

theorem rowsC195 : tabC19.rows 48 12 = true := by decide +kernel

end KSums
