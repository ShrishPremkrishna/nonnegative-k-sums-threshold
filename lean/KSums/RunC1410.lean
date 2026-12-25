import KSums.DataC14

/-! # Kernel checks of table C14: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1410 : tabC14.rows 108 9 = true := by decide +kernel

end KSums
