import KSums.DataC22

/-! # Kernel checks of table C22: rows from 24, 12 of them -/

namespace KSums

theorem rowsC223 : tabC22.rows 24 12 = true := by decide +kernel

end KSums
