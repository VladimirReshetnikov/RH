import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetGrouping

/-! # Recover a word at a prescribed lattice label and slot

An arbitrary pair of integral columns determines an in-range
position. Use the bijection on the finite word interval to find
a representative, without requiring either input to be reduced. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLatticeBox (rectKey readRect)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedPreimage bounded_preimage_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X Y U : PTm n}

def locate (A d Y U : PTm n) :=
  boundedPreimage key (pw (weight A d) d) (pairT A d) (position A d Y U)

def representative (A d Y U : PTm n) :=
  readRect (weight A d) d one (locate A d Y U)

theorem hit (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] lt (locate A d Y U) (pw (weight A d) d) ⋏
      (placed A d (representative A d Y U) ≐ position A d Y U) := by
  have h := bounded_preimage_spec key _ _ _ (key_range ia nz hd) (key_distinct ia nz hd)
    (position_lt ia nz hd iy iu)
  exact .andI h.andE₁ ((key_at _ _ _).eqSymm.eqTrans h.andE₂)

theorem key_of_hit (nz : Γ ⊢[PRAAx] nonzero (determinant A d))
    (h : Γ ⊢[PRAAx] lt (locate A d Y U) (pw (weight A d) d) ⋏
      (placed A d (representative A d Y U) ≐ position A d Y U))
    (same : Γ ⊢[PRAAx] rectKey (representative A d Y U) d one (weight A d) ≐
      rectKey X d one (weight A d)) :
    Γ ⊢[PRAAx] inst2 key (rectKey X d one (weight A d)) (pairT A d) ≐ position A d Y U :=
  (congrInst2 _ (same.eqSymm.eqTrans (read_back nz h.andE₁)) (.eqRefl _)).eqTrans
    ((key_at _ _ _).eqTrans h.andE₂)

#print axioms hit
#print axioms key_of_hit

end LeanProofs.IPRA.Analysis.RationalCosetCode
