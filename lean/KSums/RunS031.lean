import KSums.DataS03

/-! # Kernel checks of table S03: rows from 0, 20 of them -/

namespace KSums

theorem rowsS031 : tabS03.rows 0 20 = true := by decide +kernel

end KSums
