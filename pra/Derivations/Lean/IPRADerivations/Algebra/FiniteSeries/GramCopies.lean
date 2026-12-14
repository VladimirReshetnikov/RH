import IPRADerivations.Algebra.FiniteSeries.GramBlock
import IPRADerivations.Foundations.QuotientCoordinates

/-! # A Frobenius Gram row survives copying in independent coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds eq_of_quo_rem_eq)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_copies_same (p F R S t m w M W e u v : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (t*w)) (hv : Γ ⊢[PRAAx] lt v (t*w))
    (eq : Γ ⊢[PRAAx] rem u w ≐ rem v w) :
    Γ ⊢[PRAAx] frobeniusGram p F R S (copyMatrix p F t m w M) (copyWeights m w W) e (w*m) u v ≐
      frobeniusGram p F R S M W e m (quo u w) (quo v w) := by
  refine fold_blocks _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [hh] with [hp,hu,hv,eq] using [subst_gramData,subst_copyMatrix,subst_copyWeights,quo,rem]
  exact (gram_block_same _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh hu hv (bounds _ _ _ hv).andE₂ eq).eqTrans
    (gram_term_at _ _ _ _ _ _ _ _ _ _).eqSymm

theorem gram_copies_other (p F R S t m w M W e u v : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (t*w)) (hv : Γ ⊢[PRAAx] lt v (t*w))
    (ne : Γ ⊢[PRAAx] neg (rem u w ≐ rem v w)) :
    Γ ⊢[PRAAx] frobeniusGram p F R S (copyMatrix p F t m w M) (copyWeights m w W) e (w*m) u v ≐
      coeffZero p F := by
  refine fold_blocks_zero _ _ _ _ _ _ hp ?_
  ipra_enter [hh] with [hp,hu,hv,ne] using [subst_gramData,subst_copyMatrix,subst_copyWeights,neg,rem]
  exact gram_block_other _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh hu hv (bounds _ _ _ hv).andE₂ ne

/-- A row resolving a single quotient gives a row resolving the
corresponding column in the same coordinate class. -/
theorem gram_row_copies (p F R S t m w M W e u j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (t*w)) (hj : Γ ⊢[PRAAx] lt j (t*w))
    (eq : Γ ⊢[PRAAx] rem u w ≐ rem j w)
    (row : Γ ⊢[PRAAx] gramRow p F R S t M W e m (quo u w) (quo j w)) :
    Γ ⊢[PRAAx] gramRow p F R S (t*w) (copyMatrix p F t m w M) (copyWeights m w W) e (w*m) u j := by
  have diag := row.andE₁
  refine .andI ((gram_copies_same _ _ _ _ _ _ _ _ _ _ _ _ hp hu hj eq).eqTrans diag) ?_
  ipra_enter [hv,ne] with [hp,hu,eq,row] using [rem,quo,subst_gramRow]
  ipra_scope v sh Δ shifting [p,F,R,S,t,m,w,M,W,e,u,j]
  have hw := le_trans (Common.one_le_succ _) (bounds _ _ _ hv).andE₂
  unfold gramRow at row
  have off := row.andE₂
  have hq := (bounds _ _ _ hv).andE₁
  ipra_specialize off at (quo v w') as cols with [hq] using [subst_frobeniusGram,subst_coeffZero,neg]
  ipra_cases (eq_or_ne (rem u' w') (rem v w')) as [same,diff] with [hp,hu,hv,eq,hw,ne,cols]
  · refine (gram_copies_same _ _ _ _ _ _ _ _ _ _ _ _ hp hu hv same).eqTrans (cols.impE ?_)
    exact .impI (ne.wk.impE (eq_of_quo_rem_eq _ _ _ hw.wk Prf.hyp0 (eq.eqSymm.eqTrans same).wk))
  · exact gram_copies_other _ _ _ _ _ _ _ _ _ _ _ _ hp hu hv diff

#print axioms gram_copies_same
#print axioms gram_copies_other
#print axioms gram_row_copies

end LeanProofs.IPRA.Algebra.FiniteSeries
