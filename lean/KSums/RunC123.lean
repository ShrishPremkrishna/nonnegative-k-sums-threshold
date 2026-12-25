import KSums.DataC12

/-! # Kernel checks of table C12: rows from 24, 12 of them -/

namespace KSums

theorem rowsC123 : tabC12.rows 24 12 = true := by decide +kernel

end KSums
