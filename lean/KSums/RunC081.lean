import KSums.DataC08

/-! # Kernel checks of table C08: rows from 0, 20 of them -/

namespace KSums

theorem rowsC081 : tabC08.rows 0 20 = true := by decide +kernel

end KSums
