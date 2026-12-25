import KSums.DataC20

/-! # Kernel checks of table C20: rows from 108, 9 of them -/

namespace KSums

theorem rowsC2010 : tabC20.rows 108 9 = true := by decide +kernel

end KSums
