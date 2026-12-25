import KSums.DataC14

/-! # Kernel checks of table C14: rows from 24, 12 of them -/

namespace KSums

theorem rowsC143 : tabC14.rows 24 12 = true := by decide +kernel

end KSums
