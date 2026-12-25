import KSums.DataC14

/-! # Kernel checks of table C14: rows from 84, 12 of them -/

namespace KSums

theorem rowsC148 : tabC14.rows 84 12 = true := by decide +kernel

end KSums
