import KSums.DataC07

/-! # Kernel checks of table C07: rows from 60, 20 of them -/

namespace KSums

theorem rowsC074 : tabC07.rows 60 20 = true := by decide +kernel

end KSums
