import KSums.DataC08

/-! # Kernel checks of table C08: rows from 60, 20 of them -/

namespace KSums

theorem rowsC084 : tabC08.rows 60 20 = true := by decide +kernel

end KSums
