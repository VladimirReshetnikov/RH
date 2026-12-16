import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldCut

/-! # Width dichotomy for two field tests

Subtract the common dimension from the equalizer dimension.
Both are multiples of the field degree, so a selected test family
wider than one block must occupy both blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveVectorUnique (mul_of_add)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalBorderScale (border)
open RationalDeterminantOrder (diagLe)
open RationalExceptionalImage (certificate)
open RationalIndependentColumns (split_width_le subst_nullity)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (testBound)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a P H U V G b e m τ M f R B D L k : PTm n}

private theorem two_blocks {q w i : PTm n}
    (width : Γ ⊢[PRAAx] q ≐ w*i) (rows : Γ ⊢[PRAAx] e ≐ two*w)
    (cap : Γ ⊢[PRAAx] le q e) :
    Γ ⊢[PRAAx] le q w ⋎ e ≐ q := by
  ipra_rcases lt_or_le one i as big | small with [width,rows,cap]
  · exact .orI₂ (le_antisymm
      (le_congr ((mul_comm w two).eqTrans rows.eqSymm) width.eqSymm (mul_le_mul_left w big)) cap)
  exact .orI₁ (le_congr width.eqSymm (by ipra_ring) (mul_le_mul_left w small))

theorem field_tests (x : Cut n) {Y N : PTm n}
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (cert : Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q)
    (field : Γ ⊢[PRAAx] isRatField E a (two*f))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) V)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a two k (two*f) B)
    (cols : Γ ⊢[PRAAx] b ≐ k*(two*f)) (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (read : Γ ⊢[PRAAx] matEq G (matMul D B e e b) e b)
    (back : Γ ⊢[PRAAx] matEq B (matMul L G e e b) e b)
    (diag : Γ ⊢[PRAAx] diagLe Y (border N e) e)
    (det : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw x.minor two))
      (scalarAbs (determinant Y e))) (natCode (pw x.term two))) :
    Γ ⊢[PRAAx] testBound Y e x.q N f x.term x.minor := by
  have common := x.field_width sp pp data cert field hu hv hb cols rows read back
  have eq := data.andE₂.andE₁
  ipra_rw [cols] at eq using [subst_nullity,subst_matSub]
  ipra_rw [cols] at sp using [subst_symmetric]
  ipra_rw [cols] at pp using [subst_positivePivots]
  have ker := RationalBlockRank.kernel field (isBlockAlgMat_sub hu hv) sp pp
  have width := mul_of_add (ker.eqSymm.eqTrans (eq.eqTrans (congrAdd common (.eqRefl x.q))))
  have cases := two_blocks width rows (split_width_le (test_inverse cert))
  ipra_rcases cases as small | full with [diag,det]
  · exact .orI₁ (.andI small diag)
  exact .orI₂ (.andI full det)

#print axioms field_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
