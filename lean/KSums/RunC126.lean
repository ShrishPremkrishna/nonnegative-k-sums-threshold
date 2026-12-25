import KSums.DataC12

/-! # Kernel checks of table C12: rows from 60, 12 of them -/

namespace KSums

theorem rowsC126 : tabC12.rows 60 12 = true := by decide +kernel

end KSums
