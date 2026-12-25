import KSums.DataC24

/-! # Kernel checks of table C24: rows from 24, 12 of them -/

namespace KSums

theorem rowsC243 : tabC24.rows 24 12 = true := by decide +kernel

end KSums
