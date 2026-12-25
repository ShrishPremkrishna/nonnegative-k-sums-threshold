import KSums.DataC23

/-! # Kernel checks of table C23: rows from 60, 12 of them -/

namespace KSums

theorem rowsC236 : tabC23.rows 60 12 = true := by decide +kernel

end KSums
