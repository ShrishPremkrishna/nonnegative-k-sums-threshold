import KSums.DataC08

/-! # Kernel checks of table C08: rows from 40, 20 of them -/

namespace KSums

theorem rowsC083 : tabC08.rows 40 20 = true := by decide +kernel

end KSums
