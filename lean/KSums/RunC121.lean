import KSums.DataC12

/-! # Kernel checks of table C12: rows from 0, 12 of them -/

namespace KSums

theorem rowsC121 : tabC12.rows 0 12 = true := by decide +kernel

end KSums
