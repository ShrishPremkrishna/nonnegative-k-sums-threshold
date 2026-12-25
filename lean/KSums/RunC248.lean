import KSums.DataC24

/-! # Kernel checks of table C24: rows from 84, 12 of them -/

namespace KSums

theorem rowsC248 : tabC24.rows 84 12 = true := by decide +kernel

end KSums
