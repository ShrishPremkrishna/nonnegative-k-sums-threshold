import KSums.DataC23

/-! # Kernel checks of table C23: rows from 0, 12 of them -/

namespace KSums

theorem rowsC231 : tabC23.rows 0 12 = true := by decide +kernel

end KSums
