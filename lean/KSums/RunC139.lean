import KSums.DataC13

/-! # Kernel checks of table C13: rows from 96, 12 of them -/

namespace KSums

theorem rowsC139 : tabC13.rows 96 12 = true := by decide +kernel

end KSums
