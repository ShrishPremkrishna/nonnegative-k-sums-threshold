import KSums.DataC12

/-! # Kernel checks of table C12: rows from 12, 12 of them -/

namespace KSums

theorem rowsC122 : tabC12.rows 12 12 = true := by decide +kernel

end KSums
