import KSums.DataC13

/-! # Kernel checks of table C13: rows from 36, 12 of them -/

namespace KSums

theorem rowsC134 : tabC13.rows 36 12 = true := by decide +kernel

end KSums
