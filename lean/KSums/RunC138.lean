import KSums.DataC13

/-! # Kernel checks of table C13: rows from 84, 12 of them -/

namespace KSums

theorem rowsC138 : tabC13.rows 84 12 = true := by decide +kernel

end KSums
