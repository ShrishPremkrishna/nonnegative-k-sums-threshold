import KSums.DataC06

/-! # Kernel checks of table C06: rows from 60, 20 of them -/

namespace KSums

theorem rowsC064 : tabC06.rows 60 20 = true := by decide +kernel

end KSums
