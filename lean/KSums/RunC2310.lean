import KSums.DataC23

/-! # Kernel checks of table C23: rows from 108, 9 of them -/

namespace KSums

theorem rowsC2310 : tabC23.rows 108 9 = true := by decide +kernel

end KSums
