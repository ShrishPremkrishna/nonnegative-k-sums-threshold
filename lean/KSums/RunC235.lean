import KSums.DataC23

/-! # Kernel checks of table C23: rows from 48, 12 of them -/

namespace KSums

theorem rowsC235 : tabC23.rows 48 12 = true := by decide +kernel

end KSums
