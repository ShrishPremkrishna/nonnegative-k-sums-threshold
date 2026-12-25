import KSums.DataC10

/-! # Kernel checks of table C10: rows from 40, 20 of them -/

namespace KSums

theorem rowsC103 : tabC10.rows 40 20 = true := by decide +kernel

end KSums
