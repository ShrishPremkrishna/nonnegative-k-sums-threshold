import KSums.DataC10

/-! # Kernel checks of table C10: rows from 60, 20 of them -/

namespace KSums

theorem rowsC104 : tabC10.rows 60 20 = true := by decide +kernel

end KSums
