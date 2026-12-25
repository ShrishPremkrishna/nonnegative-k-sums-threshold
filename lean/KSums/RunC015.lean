import KSums.DataC01

/-! # Kernel checks of table C01: rows from 80, 20 of them -/

namespace KSums

theorem rowsC015 : tabC01.rows 80 20 = true := by decide +kernel

end KSums
