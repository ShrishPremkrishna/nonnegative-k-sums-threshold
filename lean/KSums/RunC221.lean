import KSums.DataC22

/-! # Kernel checks of table C22: rows from 0, 12 of them -/

namespace KSums

theorem rowsC221 : tabC22.rows 0 12 = true := by decide +kernel

end KSums
