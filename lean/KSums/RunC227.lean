import KSums.DataC22

/-! # Kernel checks of table C22: rows from 72, 12 of them -/

namespace KSums

theorem rowsC227 : tabC22.rows 72 12 = true := by decide +kernel

end KSums
