import KSums.DataC13

/-! # Kernel checks of table C13: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1310 : tabC13.rows 108 9 = true := by decide +kernel

end KSums
