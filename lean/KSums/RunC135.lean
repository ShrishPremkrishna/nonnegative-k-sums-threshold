import KSums.DataC13

/-! # Kernel checks of table C13: rows from 48, 12 of them -/

namespace KSums

theorem rowsC135 : tabC13.rows 48 12 = true := by decide +kernel

end KSums
