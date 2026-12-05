import PellIndex.Index8
import PellIndex.Index16
import PellIndex.Index12
import PellIndex.Index9
import PellIndex.Index7

/-!
# The five thresholds

`pell_index_thresholds` : `a(7) = 239`, `a(8) = 97`, `a(9) = 181`, `a(12) = 167`, `a(16) = 607`,
from the named statements

* `Index7.CubicFieldData`, `Index7.Index7FiniteCheck`, `Index7.RankZeroCurve` (index 7),
* `Index9.Index9FiniteCheck` (index 9),
* `Index12.Index12FiniteCheck` (index 12),
* `Index16.Index16FiniteCheck` (index 16).

The value `a(8) = 97` needs none of them (`a_eight`).
-/

namespace PellIndex

theorem pell_index_thresholds
    (hK : Index7.CubicFieldData) (h7 : Index7.Index7FiniteCheck) (hE : Index7.RankZeroCurve)
    (h9 : Index9.Index9FiniteCheck) (h12 : Index12.Index12FiniteCheck)
    (h16 : Index16.Index16FiniteCheck) :
    a 7 = 239 ∧ a 8 = 97 ∧ a 9 = 181 ∧ a 12 = 167 ∧ a 16 = 607 :=
  ⟨a_seven hK h7 hE, a_eight, a_nine h9, a_twelve h12, a_sixteen h16⟩

end PellIndex
