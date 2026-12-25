import KSums.DataC14

/-! # Kernel checks of table C14: rows from 48, 12 of them -/

namespace KSums

theorem rowsC145 : tabC14.rows 48 12 = true := by decide +kernel

end KSums
