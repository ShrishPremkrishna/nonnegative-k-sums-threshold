import KSums.DataC23

/-! # Kernel checks of table C23: rows from 96, 12 of them -/

namespace KSums

theorem rowsC239 : tabC23.rows 96 12 = true := by decide +kernel

end KSums
