import KSums.DataC10

/-! # Kernel checks of table C10: rows from 80, 20 of them -/

namespace KSums

theorem rowsC105 : tabC10.rows 80 20 = true := by decide +kernel

end KSums
