import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Core.BlockSum
import IPRADerivations.Foundations.IntervalBranch

/-! # Transposition with alternating column signs

Each successive pair of rows contributes a column and a negated column
to the dual matrix. The entry bound is unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalSignedTranspose

open_ipra
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open RationalArithmetic (negative subst_negative)
open RationalEmbeddedLength (entries column entries_at subst_entries)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d L i j b : PTm n}

private def body : PTm 3 :=
  let x := cell (var 2) (var 1) (var 0)
  below (rem (var 1) two) one x (negative x)

def dual (G d : PTm n) := table body d d G

ipra_subst dual [subst_table]

theorem dual_at (G : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (dual G d) i j ≐
      below (rem j two) one (cell G j i) (negative (cell G j i)) := by
  ipra_table hi hj [body,subst_below,subst_cell,subst_negative,rem]

theorem dual_even (G : PTm n) (hi : Γ ⊢[PRAAx] lt i d)
    (hrow : Γ ⊢[PRAAx] lt (b*two+zero) d) :
    Γ ⊢[PRAAx] cell (dual G d) i (b*two+zero) ≐ cell G (b*two+zero) i := by
  have e := (BlockSum.qr_block (Γ := Γ) (i := b) (j := zero)
    Common.two_pos Common.one_le_two).andE₂
  exact (dual_at G hi hrow).eqTrans (of_lt _ _ (lt_congr e.eqSymm (.eqRefl _) (le_refl one)))

theorem dual_odd (G : PTm n) (hi : Γ ⊢[PRAAx] lt i d)
    (hrow : Γ ⊢[PRAAx] lt (b*two+one) d) :
    Γ ⊢[PRAAx] cell (dual G d) i (b*two+one) ≐ negative (cell G (b*two+one) i) := by
  have e := (BlockSum.qr_block (Γ := Γ) (i := b) (j := one)
    Common.two_pos (le_refl two)).andE₂
  exact (dual_at G hi hrow).eqTrans (of_le _ _ (le_congr (.eqRefl _) e.eqSymm (le_refl one)))

private theorem branch_bound {x y c : PTm n}
    (h : Γ ⊢[PRAAx] bounded (embed x) L one)
    (e : Γ ⊢[PRAAx] y ≐ below c one x (negative x)) :
    Γ ⊢[PRAAx] bounded (embed y) L one := by
  ipra_cases lt_or_le c one as [yes,no] with [h,e]
  · have eq := e.eqTrans (of_lt _ _ yes)
    exact bound_congr (embed_congr eq).eqSymm (.eqRefl _) (.eqRefl _) h
  · have eq := e.eqTrans (of_le _ _ no)
    exact bound_congr ((embed_congr eq).eqTrans (embed_negative _)).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl one) h)

theorem entries_dual (h : Γ ⊢[PRAAx] entries G d d L) :
    Γ ⊢[PRAAx] entries (dual G d) d d L := by
  unfold entries column
  ipra_enter [hj,hi] with [h] using [subst_entries,subst_dual,subst_cell,subst_embed,subst_bounded]
  exact branch_bound (entries_at h hj hi) (dual_at _ hi hj)

#print axioms subst_dual
#print axioms dual_at
#print axioms dual_even
#print axioms dual_odd
#print axioms branch_bound
#print axioms entries_dual

end LeanProofs.IPRA.Analysis.RationalSignedTranspose
