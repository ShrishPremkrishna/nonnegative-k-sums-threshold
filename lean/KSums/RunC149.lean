import KSums.DataC14

/-! # Kernel checks of table C14: rows from 96, 12 of them -/

namespace KSums

theorem rowsC149 : tabC14.rows 96 12 = true := by decide +kernel

end KSums
