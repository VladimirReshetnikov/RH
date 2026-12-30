import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInjectionSupport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowTransfer

/-! # Row actions through insertion and extraction

A tensor contraction reads rows with the same second index.
Depositing into one tuple component adds a fixed offset to
that index. Pulling the final family of right factors back by
these two index functions lets both maps act on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 2290000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMatrixAlgebra
open RationalRowProducts (carries matchesAt transfer actRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i c : PTm n}

def onBlock (S : PTm 2) : PTm 2 := inst2 S (fstT (var 1) + var 0) (sndT (var 1))

def periodic (S : PTm 2) : PTm 2 := inst2 S (rem (var 0) (fstT (var 1))) (sndT (var 1))

theorem onBlock_at (S : PTm 2) (j p z : PTm n) :
    Γ ⊢[PRAAx] inst2 (onBlock S) j (pairT p z) ≐ inst2 S (p+j) z := by
  ipra_eval! [onBlock,subst_inst2]

theorem periodic_at (S : PTm 2) (j b z : PTm n) :
    Γ ⊢[PRAAx] inst2 (periodic S) j (pairT b z) ≐ inst2 S (rem j b) z := by
  ipra_eval! [periodic,subst_inst2,rem]

theorem inject_carries (S : PTm 2) (b z : PTm n) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] carries (inject c b i) (onBlock S) S (c*b) b (pairT (i*b) z) z := by
  unfold carries matchesAt
  ipra_enter [hj,hk] with [hi] using
    [subst_inject,subst_rationalEq,subst_scalarZero,subst_inst2,subst_cell,subst_pairT]
  ipra_rcases inject_support hi hj hk as zero | hit
  · exact .orI₁ zero
  · exact .orI₂ ((onBlock_at S _ _ _).eqTrans (congrInst2 S hit.eqSymm (.eqRefl _)))

theorem contraction_carries (S : PTm 2) (x r b z : PTm n) :
    Γ ⊢[PRAAx] carries (transpose (insert x r b) (r*b) b)
      (periodic S) S b (r*b) (pairT b z) z := by
  unfold carries matchesAt
  ipra_enter [hk,hj] using
    [subst_transpose,subst_insert,subst_rationalEq,subst_scalarZero,subst_inst2,subst_cell,subst_pairT]
  ipra_scope [k,j] sh Δ shifting [x]
  ipra_rcases insert_support x' hj hk as zero | hit with [hj,hk]
  · exact .orI₁ (rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hk hj)) zero)
  · exact .orI₂ ((periodic_at S _ _ _).eqTrans (congrInst2 S hit (.eqRefl _)))

#print axioms onBlock_at
#print axioms periodic_at
#print axioms inject_carries
#print axioms contraction_carries

end LeanProofs.IPRA.Analysis.RationalTensorColumn
