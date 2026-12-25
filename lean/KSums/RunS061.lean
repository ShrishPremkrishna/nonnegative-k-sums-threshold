import KSums.DataS06

/-! # Kernel checks of table S06: rows from 0, 20 of them -/

namespace KSums

theorem rowsS061 : tabS06.rows 0 20 = true := by decide +kernel

end KSums
