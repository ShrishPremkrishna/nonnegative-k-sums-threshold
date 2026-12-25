import KSums.DataC15

/-! # Kernel checks of table C15: rows from 12, 12 of them -/

namespace KSums

theorem rowsC152 : tabC15.rows 12 12 = true := by decide +kernel

end KSums
