import KSums.DataC13

/-! # Kernel checks of table C13: rows from 72, 12 of them -/

namespace KSums

theorem rowsC137 : tabC13.rows 72 12 = true := by decide +kernel

end KSums
