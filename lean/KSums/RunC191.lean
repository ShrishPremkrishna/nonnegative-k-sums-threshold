import KSums.DataC19

/-! # Kernel checks of table C19: rows from 0, 12 of them -/

namespace KSums

theorem rowsC191 : tabC19.rows 0 12 = true := by decide +kernel

end KSums
