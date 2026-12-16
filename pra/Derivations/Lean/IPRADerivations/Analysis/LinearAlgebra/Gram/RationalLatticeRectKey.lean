import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectCongruence

/-! # A single residue key for an integral rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_same)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (matEq matEq_at subst_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z M q t i j : PTm n}

def packedRow : PTm 2 :=
  rowKey (sndT (sndT (var 1))) (fstT (var 1)) (var 0) (fstT (sndT (var 1)))

def rectKey (X q t M : PTm n) :=
  packed packedRow q (pairT M (pairT t X)) (pw M t)

ipra_subst rectKey [subst_packed]

theorem packedRow_at (M t X i : PTm n) :
    Γ ⊢[PRAAx] inst2 packedRow i (pairT M (pairT t X)) ≐ rowKey X M i t := by
  ipra_eval [packedRow,subst_rowKey]

theorem rectKey_same (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (iz : Γ ⊢[PRAAx] integerRect Z q t)
    (e : Γ ⊢[PRAAx] matEq (matSub X Y q t) (scaleMat (natCode M) Z q t) q t) :
    Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M := by
  apply packed_same
  ipra_enter [hi] with [hm,ix,iy,iz,e] using [subst_pairT,subst_integerRect,subst_matEq,
    subst_matSub,subst_scaleMat,subst_natCode]
  exact (packedRow_at _ _ _ _).eqTrans ((rowKey_same hm ix iy iz e hi).eqTrans
    (packedRow_at _ _ _ _).eqSymm)

#print axioms rectKey_same

end LeanProofs.IPRA.Analysis.RationalLatticeBox
