import KSums.DataC06

/-! # Kernel checks of table C06: rows from 40, 20 of them -/

namespace KSums

theorem rowsC063 : tabC06.rows 40 20 = true := by decide +kernel

end KSums
