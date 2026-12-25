import KSums.DataC12

/-! # Kernel checks of table C12: rows from 36, 12 of them -/

namespace KSums

theorem rowsC124 : tabC12.rows 36 12 = true := by decide +kernel

end KSums
