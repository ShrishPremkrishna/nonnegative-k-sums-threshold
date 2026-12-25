import KSums.BoxC01
import KSums.BoxC02
import KSums.BoxC03
import KSums.BoxC04
import KSums.BoxC05
import KSums.BoxC06
import KSums.BoxC07
import KSums.BoxC08
import KSums.BoxC09
import KSums.BoxC10
import KSums.BoxC11
import KSums.BoxC12
import KSums.BoxC13
import KSums.BoxC14
import KSums.BoxC15
import KSums.BoxC16
import KSums.BoxC17
import KSums.BoxC18
import KSums.BoxC19
import KSums.BoxC20
import KSums.BoxC21
import KSums.BoxC22
import KSums.BoxC23
import KSums.BoxC24
import KSums.BoxC25
import KSums.OfCover

/-! # The whole cover, written by `kernel2/mkbox.py cover` -/

namespace KSums

/-- **The certificate**: 25 boxes cover `[1/4, 1 / 3)`. -/
theorem cover_all : Cover (1 / 3) :=
    cover_cons (b := 32 / 125) boxC01 boxC01_ok rfl <|
    cover_cons (b := 33 / 125) boxC02 boxC02_ok rfl <|
    cover_cons (b := 271 / 1000) boxC03 boxC03_ok rfl <|
    cover_cons (b := 277 / 1000) boxC04 boxC04_ok rfl <|
    cover_cons (b := 281 / 1000) boxC05 boxC05_ok rfl <|
    cover_cons (b := 143 / 500) boxC06 boxC06_ok rfl <|
    cover_cons (b := 29 / 100) boxC07 boxC07_ok rfl <|
    cover_cons (b := 147 / 500) boxC08 boxC08_ok rfl <|
    cover_cons (b := 297 / 1000) boxC09 boxC09_ok rfl <|
    cover_cons (b := 299 / 1000) boxC10 boxC10_ok rfl <|
    cover_cons (b := 38 / 125) boxC11 boxC11_ok rfl <|
    cover_cons (b := 307 / 1000) boxC12 boxC12_ok rfl <|
    cover_cons (b := 309 / 1000) boxC13 boxC13_ok rfl <|
    cover_cons (b := 311 / 1000) boxC14 boxC14_ok rfl <|
    cover_cons (b := 313 / 1000) boxC15 boxC15_ok rfl <|
    cover_cons (b := 63 / 200) boxC16 boxC16_ok rfl <|
    cover_cons (b := 79 / 250) boxC17 boxC17_ok rfl <|
    cover_cons (b := 1271 / 4000) boxC18 boxC18_ok rfl <|
    cover_cons (b := 159 / 500) boxC19 boxC19_ok rfl <|
    cover_cons (b := 8 / 25) boxC20 boxC20_ok rfl <|
    cover_cons (b := 161 / 500) boxC21 boxC21_ok rfl <|
    cover_cons (b := 13 / 40) boxC22 boxC22_ok rfl <|
    cover_cons (b := 163 / 500) boxC23 boxC23_ok rfl <|
    cover_cons (b := 331 / 1000) boxC24 boxC24_ok rfl <|
    cover_cons (b := 1 / 3) boxC25 boxC25_ok rfl <|
    cover_nil _

/-- **The threshold**, with no hypothesis left. -/
theorem threshold : Threshold := threshold_of_cover (by norm_num) (by norm_num) cover_all

/-- **The exact minimum** for `k / n` in `(1/4, 1 / 3)`. -/
theorem exactMinimum : ExactMinimum (1 / 3) := exactMinimum_of_cover (by norm_num) cover_all

/-- **Theorem A** on `[1/4, 1 / 3)`. -/
theorem theoremA : TheoremA (1 / 3) := theoremA_of_cover (by norm_num) cover_all

/-- **The lower bound of Theorem A**, for every bias in `[1/4, 1 / 3)` and every finite list. -/
theorem theoremABound : TheoremABound (1 / 3) := bound_of_core (by norm_num) (core_of_parts part1 part2 part3 cover_all) part10

end KSums
