import KSums.DataC10

/-! # Kernel checks of table C10: rows from 100, 17 of them -/

namespace KSums

theorem rowsC106 : tabC10.rows 100 17 = true := by decide +kernel

end KSums
