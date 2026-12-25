import KSums.DataC21

/-! # Kernel checks of table C21: rows from 36, 12 of them -/

namespace KSums

theorem rowsC214 : tabC21.rows 36 12 = true := by decide +kernel

end KSums
