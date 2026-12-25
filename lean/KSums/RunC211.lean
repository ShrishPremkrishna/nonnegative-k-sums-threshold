import KSums.DataC21

/-! # Kernel checks of table C21: rows from 0, 12 of them -/

namespace KSums

theorem rowsC211 : tabC21.rows 0 12 = true := by decide +kernel

end KSums
