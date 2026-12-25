import KSums.DataC10

/-! # Kernel checks of table C10: rows from 20, 20 of them -/

namespace KSums

theorem rowsC102 : tabC10.rows 20 20 = true := by decide +kernel

end KSums
