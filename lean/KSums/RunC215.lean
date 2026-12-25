import KSums.DataC21

/-! # Kernel checks of table C21: rows from 48, 12 of them -/

namespace KSums

theorem rowsC215 : tabC21.rows 48 12 = true := by decide +kernel

end KSums
