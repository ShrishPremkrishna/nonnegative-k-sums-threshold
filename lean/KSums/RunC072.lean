import KSums.DataC07

/-! # Kernel checks of table C07: rows from 20, 20 of them -/

namespace KSums

theorem rowsC072 : tabC07.rows 20 20 = true := by decide +kernel

end KSums
