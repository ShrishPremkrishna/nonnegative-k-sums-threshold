import KSums.DataS07

/-! # Kernel checks of table S07: rows from 40, 19 of them -/

namespace KSums

theorem rowsS073 : tabS07.rows 40 19 = true := by decide +kernel

end KSums
