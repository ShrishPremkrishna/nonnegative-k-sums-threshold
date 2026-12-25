import KSums.DataC06

/-! # Kernel checks of table C06: rows from 100, 17 of them -/

namespace KSums

theorem rowsC066 : tabC06.rows 100 17 = true := by decide +kernel

end KSums
