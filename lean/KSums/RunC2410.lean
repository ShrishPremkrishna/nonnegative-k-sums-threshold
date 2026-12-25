import KSums.DataC24

/-! # Kernel checks of table C24: rows from 108, 9 of them -/

namespace KSums

theorem rowsC2410 : tabC24.rows 108 9 = true := by decide +kernel

end KSums
