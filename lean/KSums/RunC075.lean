import KSums.DataC07

/-! # Kernel checks of table C07: rows from 80, 20 of them -/

namespace KSums

theorem rowsC075 : tabC07.rows 80 20 = true := by decide +kernel

end KSums
