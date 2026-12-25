import KSums.DataC21

/-! # Kernel checks of table C21: rows from 72, 12 of them -/

namespace KSums

theorem rowsC217 : tabC21.rows 72 12 = true := by decide +kernel

end KSums
