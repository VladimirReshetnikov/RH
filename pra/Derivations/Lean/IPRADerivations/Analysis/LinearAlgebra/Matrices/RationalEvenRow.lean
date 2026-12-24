import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Core.BlockSum
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # Selecting the even rows of a matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalSignedTranspose

open_ipra
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b d j : PTm n}

private def evenBody : PTm 3 := below (rem (var 1) two) one scalarOne scalarZero

/-- Left multiplication by this row sums the rows numbered 0, 2, 4, … . -/
def evenRow (d : PTm n) := table evenBody one d zero

ipra_subst evenRow [subst_table]

theorem selector_at (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (evenRow d) zero j ≐ below (rem j two) one scalarOne scalarZero := by
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  ipra_table hi hj [evenBody,subst_below,rem,subst_ap2,InductTactics.subst_two,subst_scalarOne,subst_scalarZero]

theorem even_at (h : Γ ⊢[PRAAx] lt (b*two+zero) d) :
    Γ ⊢[PRAAx] cell (evenRow d) zero (b*two+zero) ≐ scalarOne := by
  refine (selector_at h).eqTrans (of_lt _ _ ?_)
  have e := (BlockSum.qr_block (Γ := Γ) (i := b) (j := zero) Common.two_pos Common.one_le_two).andE₂
  exact lt_congr e.eqSymm (.eqRefl _) (le_refl one)

theorem odd_at (h : Γ ⊢[PRAAx] lt (b*two+one) d) :
    Γ ⊢[PRAAx] cell (evenRow d) zero (b*two+one) ≐ scalarZero := by
  refine (selector_at h).eqTrans (of_le _ _ ?_)
  have e := (BlockSum.qr_block (Γ := Γ) (i := b) (j := one) Common.two_pos (le_refl two)).andE₂
  exact le_congr (.eqRefl _) e.eqSymm (le_refl one)

#print axioms selector_at
#print axioms even_at
#print axioms odd_at

end LeanProofs.IPRA.Analysis.RationalSignedTranspose
