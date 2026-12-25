import KSums.DataC09

/-! # Kernel checks of table C09: rows from 20, 20 of them -/

namespace KSums

theorem rowsC092 : tabC09.rows 20 20 = true := by decide +kernel

end KSums
