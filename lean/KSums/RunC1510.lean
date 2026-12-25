import KSums.DataC15

/-! # Kernel checks of table C15: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1510 : tabC15.rows 108 9 = true := by decide +kernel

end KSums
