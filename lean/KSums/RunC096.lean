import KSums.DataC09

/-! # Kernel checks of table C09: rows from 100, 17 of them -/

namespace KSums

theorem rowsC096 : tabC09.rows 100 17 = true := by decide +kernel

end KSums
