/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.SiblingScore

/-! # Three exact half-rate sibling populations

The three tables target different field sizes. Entries above the largest
permitted total serve as exclusions. Every count is evaluated by the kernel.
-/

namespace ProximityGap.SiblingScore

set_option maxRecDepth 20000

def fullTable : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![11,11,11,11,11], ![11,11,11,11,11], ![11,11,11,11,11], ![11,11,11,11,11], ![11,11,11,11,11]],
    ![![11,11,11,11,11], ![11,11,11,11,11], ![11,7,1,9,11], ![11,11,11,11,11], ![11,11,11,11,11]],
    ![![11,11,11,11,11], ![11,9,1,7,11], ![11,1,0,1,11], ![11,9,1,7,11], ![11,11,11,11,11]],
    ![![11,11,11,11,11], ![11,11,11,11,11], ![11,7,1,9,11], ![11,11,11,11,11], ![11,11,11,11,11]],
    ![![11,11,11,11,11], ![11,11,11,11,11], ![11,11,11,11,11], ![11,11,11,11,11], ![11,11,11,11,11]]]

def fullTax (t : Triple) : ℕ := fullTable t.1 t.2.1 t.2.2
def fullMask : Finset ℕ := {1, 3, 10}

theorem full_counts : population fullTax fullMask = 44318220624565155935032017685359422865408 ∧
    volume fullTax fullMask = 455382 := by
  decide +kernel

#print axioms full_counts

def halfTable : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![10,10,10,10,10], ![10,10,10,10,10], ![10,10,10,10,10], ![10,10,10,10,10], ![10,10,10,10,10]],
    ![![10,10,10,10,10], ![10,5,4,5,10], ![10,4,2,4,10], ![10,5,4,5,10], ![10,10,10,10,10]],
    ![![10,10,10,10,10], ![10,4,2,4,10], ![7,2,0,2,7], ![10,4,2,4,10], ![10,10,10,10,10]],
    ![![10,10,10,10,10], ![10,5,4,5,10], ![10,4,2,4,10], ![10,5,4,5,10], ![10,10,10,10,10]],
    ![![10,10,10,10,10], ![10,10,10,10,10], ![10,10,10,10,10], ![10,10,10,10,10], ![10,10,10,10,10]]]

def halfTax (t : Triple) : ℕ := halfTable t.1 t.2.1 t.2.2
def halfMask : Finset ℕ := {2, 5, 6, 9}

theorem half_counts : population halfTax halfMask = 21790928892117190578540360312969077194752 ∧
    volume halfTax halfMask = 103806 := by
  decide +kernel

#print axioms half_counts

def blsTable : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![14,14,14,14,14], ![14,14,14,14,14], ![14,14,14,14,14], ![14,14,14,14,14], ![14,14,14,14,14]],
    ![![14,14,14,14,14], ![14,7,8,7,14], ![14,4,5,6,14], ![14,7,8,7,14], ![14,14,14,14,14]],
    ![![14,14,14,14,14], ![14,6,5,4,14], ![12,3,0,3,12], ![14,6,5,4,14], ![14,14,14,14,14]],
    ![![14,14,14,14,14], ![14,7,8,7,14], ![14,4,5,6,14], ![14,7,8,7,14], ![14,14,14,14,14]],
    ![![14,14,14,14,14], ![14,14,14,14,14], ![14,14,14,14,14], ![14,14,14,14,14], ![14,14,14,14,14]]]

def blsTax (t : Triple) : ℕ := blsTable t.1 t.2.1 t.2.2
def blsMask : Finset ℕ := {3, 5, 7, 9, 11, 13}

theorem bls_counts : population blsTax blsMask = 19845317347029040135893115030770699730944 ∧
    volume blsTax blsMask = 87198 := by
  decide +kernel

#print axioms bls_counts

end ProximityGap.SiblingScore
