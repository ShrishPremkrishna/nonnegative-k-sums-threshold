import KSums.DataC14

/-! # Kernel checks of table C14: rows from 72, 12 of them -/

namespace KSums

theorem rowsC147 : tabC14.rows 72 12 = true := by decide +kernel

end KSums
