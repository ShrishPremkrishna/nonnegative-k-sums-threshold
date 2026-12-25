import KSums.DataS03

/-! # Kernel checks of table S03: rows from 20, 20 of them -/

namespace KSums

theorem rowsS032 : tabS03.rows 20 20 = true := by decide +kernel

end KSums
