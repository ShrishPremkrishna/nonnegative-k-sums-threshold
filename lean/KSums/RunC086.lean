import KSums.DataC08

/-! # Kernel checks of table C08: rows from 100, 17 of them -/

namespace KSums

theorem rowsC086 : tabC08.rows 100 17 = true := by decide +kernel

end KSums
