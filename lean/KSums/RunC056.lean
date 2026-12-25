import KSums.DataC05

/-! # Kernel checks of table C05: rows from 100, 17 of them -/

namespace KSums

theorem rowsC056 : tabC05.rows 100 17 = true := by decide +kernel

end KSums
