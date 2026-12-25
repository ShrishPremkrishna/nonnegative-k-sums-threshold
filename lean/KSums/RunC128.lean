import KSums.DataC12

/-! # Kernel checks of table C12: rows from 84, 12 of them -/

namespace KSums

theorem rowsC128 : tabC12.rows 84 12 = true := by decide +kernel

end KSums
