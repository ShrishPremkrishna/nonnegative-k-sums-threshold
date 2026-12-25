import KSums.DataC09

/-! # Kernel checks of table C09: rows from 0, 20 of them -/

namespace KSums

theorem rowsC091 : tabC09.rows 0 20 = true := by decide +kernel

end KSums
