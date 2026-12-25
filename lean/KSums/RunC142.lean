import KSums.DataC14

/-! # Kernel checks of table C14: rows from 12, 12 of them -/

namespace KSums

theorem rowsC142 : tabC14.rows 12 12 = true := by decide +kernel

end KSums
