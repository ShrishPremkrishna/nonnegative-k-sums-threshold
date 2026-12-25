import KSums.DataC24

/-! # Kernel checks of table C24: rows from 36, 12 of them -/

namespace KSums

theorem rowsC244 : tabC24.rows 36 12 = true := by decide +kernel

end KSums
