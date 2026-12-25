import KSums.DataC22

/-! # Kernel checks of table C22: rows from 60, 12 of them -/

namespace KSums

theorem rowsC226 : tabC22.rows 60 12 = true := by decide +kernel

end KSums
