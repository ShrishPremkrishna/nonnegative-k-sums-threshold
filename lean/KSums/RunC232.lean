import KSums.DataC23

/-! # Kernel checks of table C23: rows from 12, 12 of them -/

namespace KSums

theorem rowsC232 : tabC23.rows 12 12 = true := by decide +kernel

end KSums
