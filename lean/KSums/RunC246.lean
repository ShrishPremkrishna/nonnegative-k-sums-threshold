import KSums.DataC24

/-! # Kernel checks of table C24: rows from 60, 12 of them -/

namespace KSums

theorem rowsC246 : tabC24.rows 60 12 = true := by decide +kernel

end KSums
