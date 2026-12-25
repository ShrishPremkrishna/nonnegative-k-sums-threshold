import KSums.DataC22

/-! # Kernel checks of table C22: rows from 84, 12 of them -/

namespace KSums

theorem rowsC228 : tabC22.rows 84 12 = true := by decide +kernel

end KSums
