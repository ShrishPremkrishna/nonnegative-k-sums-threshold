import KSums.DataC24

/-! # Kernel checks of table C24: rows from 0, 12 of them -/

namespace KSums

theorem rowsC241 : tabC24.rows 0 12 = true := by decide +kernel

end KSums
