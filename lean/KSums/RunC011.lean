import KSums.DataC01

/-! # Kernel checks of table C01: rows from 0, 20 of them -/

namespace KSums

theorem rowsC011 : tabC01.rows 0 20 = true := by decide +kernel

end KSums
