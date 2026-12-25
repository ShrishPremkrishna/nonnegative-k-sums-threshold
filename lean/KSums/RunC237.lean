import KSums.DataC23

/-! # Kernel checks of table C23: rows from 72, 12 of them -/

namespace KSums

theorem rowsC237 : tabC23.rows 72 12 = true := by decide +kernel

end KSums
