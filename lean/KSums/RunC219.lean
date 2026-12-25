import KSums.DataC21

/-! # Kernel checks of table C21: rows from 96, 12 of them -/

namespace KSums

theorem rowsC219 : tabC21.rows 96 12 = true := by decide +kernel

end KSums
