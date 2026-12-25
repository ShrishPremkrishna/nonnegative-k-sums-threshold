import KSums.DataC21

/-! # Kernel checks of table C21: rows from 60, 12 of them -/

namespace KSums

theorem rowsC216 : tabC21.rows 60 12 = true := by decide +kernel

end KSums
