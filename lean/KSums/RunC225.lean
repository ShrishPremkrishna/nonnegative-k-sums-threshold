import KSums.DataC22

/-! # Kernel checks of table C22: rows from 48, 12 of them -/

namespace KSums

theorem rowsC225 : tabC22.rows 48 12 = true := by decide +kernel

end KSums
