import KSums.DataC12

/-! # Kernel checks of table C12: rows from 48, 12 of them -/

namespace KSums

theorem rowsC125 : tabC12.rows 48 12 = true := by decide +kernel

end KSums
