import KSums.DataC22

/-! # Kernel checks of table C22: rows from 108, 9 of them -/

namespace KSums

theorem rowsC2210 : tabC22.rows 108 9 = true := by decide +kernel

end KSums
