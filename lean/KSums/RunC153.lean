import KSums.DataC15

/-! # Kernel checks of table C15: rows from 24, 12 of them -/

namespace KSums

theorem rowsC153 : tabC15.rows 24 12 = true := by decide +kernel

end KSums
