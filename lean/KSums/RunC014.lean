import KSums.DataC01

/-! # Kernel checks of table C01: rows from 60, 20 of them -/

namespace KSums

theorem rowsC014 : tabC01.rows 60 20 = true := by decide +kernel

end KSums
