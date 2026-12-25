import KSums.DataC01

/-! # Kernel checks of table C01: rows from 20, 20 of them -/

namespace KSums

theorem rowsC012 : tabC01.rows 20 20 = true := by decide +kernel

end KSums
