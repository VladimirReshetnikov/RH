import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeList
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameRadii
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameColorCount

/-! # Frame colors computed from two arrays and three lists of residues

Use n² slots for both arrays, allowing a zero row for the shared
vectors. Store a whole residue class of the definite complement in
one digit per column, whose radix depends on the corank j. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 10800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ResidueWords (code code_lt same_digit same_rem subst_code)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (args subst_args mask mask_at radius subst_radius)

structure FrameWords where
  cellRank : PTm 2
  products : PTm 2
  lift : PTm 2
  residue : PTm 2
  shared : PTm 2
  isotropic : PTm 2

namespace FrameWords

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {K : PTm 2}
variable {G N i k x b n j f : PTm q}

def index (b n f : PTm q) := pw b (two * pw n (num 3) * f)
ipra_subst index

def colors (C : FrameWords) : FrameColors :=
  let x := fstT (var 1)
  let u := sndT (var 1)
  let b := fstT (fstT u)
  let n := sndT (fstT u)
  let j := fstT (sndT u)
  let f := sndT (sndT u)
  let i := var 0
  ⟨mask C.cellRank,
    series C.products (n*n) (pairT i x) (two*f) (pw b (num 135*n)),
    code C.lift n (pairT i x) (index b n f),
    code C.residue n (pairT i x) (pw (index b n f) j),
    series C.shared (n*n) (pairT i x) (two*f) (pw b (num 183*pw n two)),
    code C.isotropic (n*n) (pairT i x) (index b n f)⟩

section
variable (C : FrameWords) (i x b n j f : PTm q)

theorem rank_at :
    Γ ⊢[PRAAx] inst2 C.colors.cellRank i (args x b n j f) ≐ inst2 C.cellRank i x :=
  mask_at _ _ _ _ _ _ _

theorem products_at :
    Γ ⊢[PRAAx] inst2 C.colors.products i (args x b n j f) ≐
      series C.products (n*n) (pairT i x) (two*f) (pw b (num 135*n)) := by
  unfold args
  dsimp only [colors]
  ipra_eval [subst_series]

theorem lift_at :
    Γ ⊢[PRAAx] inst2 C.colors.lift i (args x b n j f) ≐
      code C.lift n (pairT i x) (index b n f) := by
  unfold args
  dsimp only [colors]
  ipra_eval [subst_code,subst_index]

theorem residue_at :
    Γ ⊢[PRAAx] inst2 C.colors.residue i (args x b n j f) ≐
      code C.residue n (pairT i x) (pw (index b n f) j) := by
  unfold args
  dsimp only [colors]
  ipra_eval [subst_code,subst_index]

theorem short_at :
    Γ ⊢[PRAAx] inst2 C.colors.short i (args x b n j f) ≐
      series C.shared (n*n) (pairT i x) (two*f) (pw b (num 183*pw n two)) := by
  unfold args
  dsimp only [colors]
  ipra_eval [subst_series]

theorem isotropic_at :
    Γ ⊢[PRAAx] inst2 C.colors.isotropic i (args x b n j f) ≐
      code C.isotropic (n*n) (pairT i x) (index b n f) := by
  unfold args
  dsimp only [colors]
  ipra_eval [subst_code,subst_index]

end

#print axioms products_at
#print axioms residue_at
#print axioms short_at

end FrameWords
end LeanProofs.IPRA.Analysis.RationalLatticeBox
