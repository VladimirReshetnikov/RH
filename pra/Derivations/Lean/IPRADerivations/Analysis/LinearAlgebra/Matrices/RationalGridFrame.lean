import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUniformRepetitions

/-! # An explicit bounded-denominator four-copy basis for a repeated grid

The column count per component is 4(q−1)(p−1), independently of the
number of repeated rows. The denominator is q(q−1)p(p−1)R for every
component and remains the same after their orthogonal direct sum. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalIntegralBlocks (integerRect)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p R : PTm n}

def gridBasis (q p R : PTm n) :=
  repeatBasis (pairBasis q p) R ((q*p)*num 4) (gridWidth q p) (pred p*pred q)

def repeatedBasis (q p R M : PTm n) :=
  matKron (identityMat M) (gridBasis q p R) M M ((R*(q*p))*num 4) (gridWidth q p)

ipra_subst gridBasis [subst_repeatBasis,subst_pairBasis,subst_gridWidth]
ipra_subst repeatedBasis [subst_matKron,subst_gridBasis,subst_identityMat,subst_gridWidth]

theorem denominator_positive (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le one (gridDenominator q p R) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (le_trans Common.one_le_two hq) (pred_positive hq))
    (Common.one_le_mul _ _ (le_trans Common.one_le_two hp) (pred_positive hp))) hr

theorem grid_laws (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] le one R) :
    let d := num 4
    let b := R*(q*p)
    Γ ⊢[PRAAx] certified (gridBasis q p R) (matKron (grid q p R) (identityMat d) b b d d)
      (b*d) (gridWidth q p) (gridDenominator q p R) := by
  intro d b
  have width : Γ ⊢[PRAAx] gridWidth q p ≐ (pred p*pred q)*d := (mul_assoc _ _ _).eqSymm
  have h := repeat_laws _ width hr (pair_laws hq hp)
  exact resize (change_kernel h (matEq_symm (associate R (q*p) d)))
    (mul_assoc _ _ _).eqSymm (.eqRefl _) (.eqRefl _)

theorem repeated_laws (M : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] le one R) :
    let d := num 4
    let b := M*(R*(q*p))
    let k := M*gridWidth q p
    let F := repeatedBasis q p R M
    Γ ⊢[PRAAx] matEq (matMul (transpose F (b*d) k) F k (b*d) k) (identityMat k) k k ⋏
      matEq (matMul F (transpose F (b*d) k) (b*d) k (b*d))
        (matKron (repeatedGrid q p R M) (identityMat d) b b d d) (b*d) (b*d) ⋏
      integerRect (scaleMat (natCode (gridDenominator q p R)) F (b*d) k) (b*d) k := by
  intro d b k F
  have h := tensor_left M (grid_laws hq hp hr)
  exact resize (change_kernel h (matEq_symm (associate M (R*(q*p)) d)))
    (mul_assoc _ _ _).eqSymm (.eqRefl _) (.eqRefl _)

#print axioms denominator_positive
#print axioms grid_laws
#print axioms repeated_laws

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
