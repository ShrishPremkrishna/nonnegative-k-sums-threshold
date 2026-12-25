import KSums.DataC01

/-! # Kernel checks of table C01: rows from 100, 17 of them -/

namespace KSums

theorem rowsC016 : tabC01.rows 100 17 = true := by decide +kernel

end KSums
