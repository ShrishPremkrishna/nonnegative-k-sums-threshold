import KSums.DataC14

/-! # Kernel checks of table C14: rows from 60, 12 of them -/

namespace KSums

theorem rowsC146 : tabC14.rows 60 12 = true := by decide +kernel

end KSums
