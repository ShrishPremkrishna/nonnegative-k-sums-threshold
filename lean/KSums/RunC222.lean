import KSums.DataC22

/-! # Kernel checks of table C22: rows from 12, 12 of them -/

namespace KSums

theorem rowsC222 : tabC22.rows 12 12 = true := by decide +kernel

end KSums
