import KSums.DataC21

/-! # Kernel checks of table C21: rows from 108, 9 of them -/

namespace KSums

theorem rowsC2110 : tabC21.rows 108 9 = true := by decide +kernel

end KSums
