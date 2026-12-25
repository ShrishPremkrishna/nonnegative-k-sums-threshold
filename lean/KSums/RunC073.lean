import KSums.DataC07

/-! # Kernel checks of table C07: rows from 40, 20 of them -/

namespace KSums

theorem rowsC073 : tabC07.rows 40 20 = true := by decide +kernel

end KSums
