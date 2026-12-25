import KSums.DataC22

/-! # Kernel checks of table C22: rows from 36, 12 of them -/

namespace KSums

theorem rowsC224 : tabC22.rows 36 12 = true := by decide +kernel

end KSums
