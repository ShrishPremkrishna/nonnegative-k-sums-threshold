import KSums.DataC12

/-! # Kernel checks of table C12: rows from 96, 12 of them -/

namespace KSums

theorem rowsC129 : tabC12.rows 96 12 = true := by decide +kernel

end KSums
