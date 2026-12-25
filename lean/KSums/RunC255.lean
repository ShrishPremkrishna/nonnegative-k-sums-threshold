import KSums.DataC25

/-! # Kernel checks of table C25: rows from 48, 12 of them -/

namespace KSums

theorem rowsC255 : tabC25.rows 48 12 = true := by decide +kernel

end KSums
