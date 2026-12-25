import KSums.DataC09

/-! # Kernel checks of table C09: rows from 40, 20 of them -/

namespace KSums

theorem rowsC093 : tabC09.rows 40 20 = true := by decide +kernel

end KSums
