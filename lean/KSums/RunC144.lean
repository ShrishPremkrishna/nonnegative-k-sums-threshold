import KSums.DataC14

/-! # Kernel checks of table C14: rows from 36, 12 of them -/

namespace KSums

theorem rowsC144 : tabC14.rows 36 12 = true := by decide +kernel

end KSums
