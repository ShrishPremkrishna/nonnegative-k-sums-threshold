import KSums.DataC22

/-! # Kernel checks of table C22: rows from 96, 12 of them -/

namespace KSums

theorem rowsC229 : tabC22.rows 96 12 = true := by decide +kernel

end KSums
