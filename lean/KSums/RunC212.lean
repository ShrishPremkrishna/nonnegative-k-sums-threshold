import KSums.DataC21

/-! # Kernel checks of table C21: rows from 12, 12 of them -/

namespace KSums

theorem rowsC212 : tabC21.rows 12 12 = true := by decide +kernel

end KSums
