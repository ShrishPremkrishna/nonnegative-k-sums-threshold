import KSums.DataC12

/-! # Kernel checks of table C12: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1210 : tabC12.rows 108 9 = true := by decide +kernel

end KSums
