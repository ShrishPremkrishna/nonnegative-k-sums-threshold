import KSums.DataC23

/-! # Kernel checks of table C23: rows from 36, 12 of them -/

namespace KSums

theorem rowsC234 : tabC23.rows 36 12 = true := by decide +kernel

end KSums
