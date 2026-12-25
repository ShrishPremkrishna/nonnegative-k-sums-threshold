import KSums.DataC24

/-! # Kernel checks of table C24: rows from 72, 12 of them -/

namespace KSums

theorem rowsC247 : tabC24.rows 72 12 = true := by decide +kernel

end KSums
