import KSums.DataC23

/-! # Kernel checks of table C23: rows from 24, 12 of them -/

namespace KSums

theorem rowsC233 : tabC23.rows 24 12 = true := by decide +kernel

end KSums
