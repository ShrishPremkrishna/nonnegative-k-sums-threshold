import KSums.DataC09

/-! # Kernel checks of table C09: rows from 60, 20 of them -/

namespace KSums

theorem rowsC094 : tabC09.rows 60 20 = true := by decide +kernel

end KSums
