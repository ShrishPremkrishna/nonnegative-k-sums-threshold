import KSums.DataC09

/-! # Kernel checks of table C09: rows from 80, 20 of them -/

namespace KSums

theorem rowsC095 : tabC09.rows 80 20 = true := by decide +kernel

end KSums
