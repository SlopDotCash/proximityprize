/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude
-/

import ArkLib.Data.List.Lemmas
import CompPoly.Data.Array.Lemmas

/-! CompPoly supplies the array API. Retain the original spelling of the empty-array lemma. -/

namespace Array

/-- Compatibility alias for the earlier spelling of `findIdxRev?_empty_none`. -/
theorem findIdxRev?_emtpy_none {α : Type*} {cond} {as : Array α} (h : as = #[]) :
    findIdxRev? cond as = none :=
  findIdxRev?_empty_none h

end Array
