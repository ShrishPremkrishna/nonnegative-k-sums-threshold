import KSums.DataC07

/-! # Kernel checks of table C07: rows from 100, 17 of them -/

namespace KSums

theorem rowsC076 : tabC07.rows 100 17 = true := by decide +kernel

end KSums
