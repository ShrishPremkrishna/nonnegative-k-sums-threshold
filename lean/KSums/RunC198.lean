import KSums.DataC19

/-! # Kernel checks of table C19: rows from 84, 12 of them -/

namespace KSums

theorem rowsC198 : tabC19.rows 84 12 = true := by decide +kernel

end KSums
