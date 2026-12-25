import KSums.DataC07

/-! # Kernel checks of table C07: rows from 0, 20 of them -/

namespace KSums

theorem rowsC071 : tabC07.rows 0 20 = true := by decide +kernel

end KSums
