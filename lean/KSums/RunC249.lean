import KSums.DataC24

/-! # Kernel checks of table C24: rows from 96, 12 of them -/

namespace KSums

theorem rowsC249 : tabC24.rows 96 12 = true := by decide +kernel

end KSums
