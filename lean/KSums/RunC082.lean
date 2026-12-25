import KSums.DataC08

/-! # Kernel checks of table C08: rows from 20, 20 of them -/

namespace KSums

theorem rowsC082 : tabC08.rows 20 20 = true := by decide +kernel

end KSums
