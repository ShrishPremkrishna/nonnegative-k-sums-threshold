import KSums.DataC24

/-! # Kernel checks of table C24: rows from 12, 12 of them -/

namespace KSums

theorem rowsC242 : tabC24.rows 12 12 = true := by decide +kernel

end KSums
