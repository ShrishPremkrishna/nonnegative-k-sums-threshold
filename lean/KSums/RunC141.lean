import KSums.DataC14

/-! # Kernel checks of table C14: rows from 0, 12 of them -/

namespace KSums

theorem rowsC141 : tabC14.rows 0 12 = true := by decide +kernel

end KSums
