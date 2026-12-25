import KSums.DataS07

/-! # Kernel checks of table S07: rows from 0, 20 of them -/

namespace KSums

theorem rowsS071 : tabS07.rows 0 20 = true := by decide +kernel

end KSums
