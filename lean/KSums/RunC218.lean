import KSums.DataC21

/-! # Kernel checks of table C21: rows from 84, 12 of them -/

namespace KSums

theorem rowsC218 : tabC21.rows 84 12 = true := by decide +kernel

end KSums
