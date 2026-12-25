import KSums.DataC10

/-! # Kernel checks of table C10: rows from 0, 20 of them -/

namespace KSums

theorem rowsC101 : tabC10.rows 0 20 = true := by decide +kernel

end KSums
