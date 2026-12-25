import KSums.DataC25

/-! # Kernel checks of table C25: rows from 84, 12 of them -/

namespace KSums

theorem rowsC258 : tabC25.rows 84 12 = true := by decide +kernel

end KSums
