import KSums.DataS06

/-! # Kernel checks of table S06: rows from 40, 19 of them -/

namespace KSums

theorem rowsS063 : tabS06.rows 40 19 = true := by decide +kernel

end KSums
