/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.SiblingScore

/-! # Three revised half-rate sibling populations

The three tables target different field sizes. Entries above the largest
permitted total serve as exclusions. Every count is evaluated by the kernel.
-/

namespace ProximityGap.SiblingScore.Stronger

set_option maxRecDepth 20000

def fullTable : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![36,36,36,36,36], ![36,36,35,36,36], ![36,36,26,35,36], ![36,36,35,36,36], ![36,36,36,36,36]],
    ![![36,36,35,36,36], ![36,21,18,21,36], ![35,10,9,18,35], ![36,21,18,21,36], ![36,36,35,36,36]],
    ![![36,35,26,36,36], ![35,18,9,10,35], ![26,7,0,7,26], ![35,18,9,10,35], ![36,35,26,36,36]],
    ![![36,36,35,36,36], ![36,21,18,21,36], ![35,10,9,18,35], ![36,21,18,21,36], ![36,36,35,36,36]],
    ![![36,36,36,36,36], ![36,36,35,36,36], ![36,36,26,35,36], ![36,36,35,36,36], ![36,36,36,36,36]]]

def fullTax (t : Triple) : ℕ := fullTable t.1 t.2.1 t.2.2
def fullMask : Finset ℕ := {7, 9, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35}

theorem full_counts : population fullTax fullMask = 46014420222617220091686736315075566501888 ∧
    volume fullTax fullMask = 403506 := by
  decide +kernel

#print axioms full_counts

def halfTable : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![22,22,22,22,22], ![22,22,21,22,22], ![22,22,14,21,22], ![22,22,21,22,22], ![22,22,22,22,22]],
    ![![22,22,21,22,22], ![22,13,12,13,22], ![21,6,7,10,21], ![22,13,12,13,22], ![22,22,21,22,22]],
    ![![22,21,14,22,22], ![21,10,7,6,21], ![14,5,0,5,14], ![21,10,7,6,21], ![22,21,14,22,22]],
    ![![22,22,21,22,22], ![22,13,12,13,22], ![21,6,7,12,21], ![22,13,12,13,22], ![22,22,21,22,22]],
    ![![22,22,22,22,22], ![22,22,21,22,22], ![22,22,16,21,22], ![22,22,21,22,22], ![22,22,22,22,22]]]

def halfTax (t : Triple) : ℕ := halfTable t.1 t.2.1 t.2.2
def halfMask : Finset ℕ := {5, 7, 11, 13, 15, 17, 19, 21}

theorem half_counts : population halfTax halfMask = 21878471549202104667215190029239056334848 ∧
    volume halfTax halfMask = 80658 := by
  decide +kernel

#print axioms half_counts

def blsTable : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![30,30,30,30,30], ![30,30,30,30,30], ![30,30,20,30,30], ![30,30,30,30,30], ![30,30,30,30,30]],
    ![![30,30,30,30,30], ![30,17,18,17,30], ![29,8,9,16,29], ![30,17,18,17,30], ![30,30,30,30,30]],
    ![![30,30,20,30,30], ![29,16,9,10,29], ![20,7,0,7,20], ![29,16,9,10,29], ![30,30,20,30,30]],
    ![![30,30,30,30,30], ![30,17,18,17,30], ![29,10,9,16,29], ![30,17,18,17,30], ![30,30,30,30,30]],
    ![![30,30,30,30,30], ![30,30,30,30,30], ![30,30,20,30,30], ![30,30,30,30,30], ![30,30,30,30,30]]]

def blsTax (t : Triple) : ℕ := blsTable t.1 t.2.1 t.2.2
def blsMask : Finset ℕ := {7, 9, 15, 17, 19, 21, 23, 25, 27, 29}

theorem bls_counts : population blsTax blsMask = 19777978495315661628144164300101093687296 ∧
    volume blsTax blsMask = 56646 := by
  decide +kernel

#print axioms bls_counts

end ProximityGap.SiblingScore.Stronger
