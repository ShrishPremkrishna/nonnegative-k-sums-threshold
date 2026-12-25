import KSums.DataS03

/-! # Kernel checks of table S03: rows from 40, 19 of them -/

namespace KSums

theorem rowsS033 : tabS03.rows 40 19 = true := by decide +kernel

end KSums
