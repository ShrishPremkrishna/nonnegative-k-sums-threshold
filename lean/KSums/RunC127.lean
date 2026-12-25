import KSums.DataC12

/-! # Kernel checks of table C12: rows from 72, 12 of them -/

namespace KSums

theorem rowsC127 : tabC12.rows 72 12 = true := by decide +kernel

end KSums
