import KSums.DataS06

/-! # Kernel checks of table S06: rows from 20, 20 of them -/

namespace KSums

theorem rowsS062 : tabS06.rows 20 20 = true := by decide +kernel

end KSums
