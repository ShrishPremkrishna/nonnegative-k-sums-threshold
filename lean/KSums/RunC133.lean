import KSums.DataC13

/-! # Kernel checks of table C13: rows from 24, 12 of them -/

namespace KSums

theorem rowsC133 : tabC13.rows 24 12 = true := by decide +kernel

end KSums
