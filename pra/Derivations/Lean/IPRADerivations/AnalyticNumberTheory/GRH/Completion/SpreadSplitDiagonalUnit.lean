import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalProduct

/-! A nonzero scalar gives a member of the enumerated group.
Read the kernel test one coordinate at a time and cancel
the corresponding power of the scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

def isUnit (p a : PTm n) := gcd a p ≐ one

theorem subst_isUnit {m : ℕ} (σ : Fin n → PTm m) (p a : PTm n) :
    (isUnit p a).subst σ = isUnit (Syn.subst σ p) (Syn.subst σ a) := by
  change (Syn.subst σ (gcd a p) ≐ Syn.subst σ one) = _
  rw [SievePairSum.subst_gcd']
  simp only [isUnit,one,PTm.subst_succ,PTm.subst_zero]

theorem trivial_kernel (p N s r k a l u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (hl : Γ ⊢[PRAAx] lt l s)
    (hu : Γ ⊢[PRAAx] lt u (pw p N))
    (h : Γ ⊢[PRAAx] vanishes p N (diagonal p N s r k a) l u ≐ one) :
    Γ ⊢[PRAAx] u ≐ zero := by
  have hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift u) (var 0) ≐ digit (Syn.shift p) zero (var 0)) := by
    ipra_enter [hi] with [hp,ha,hl,h] using
      [subst_digit,subst_vanishes,subst_diagonal,subst_isUnit]
    have e := (diagonal_row _ _ _ _ _ _ _ _ _ hp hl hi).eqSymm.eqTrans
      (read_row _ _ _ _ _ _ h hi)
    have z := SpreadKrylov.cancel_edge _ _ _ hp (PowerResidue.cop_pw hp ha _) e
    exact (rem_rem' _ (Common.pos_of_two_le hp)).eqSymm.eqTrans
      (z.eqTrans (coef_zero_word (le_trans Common.one_le_two hp) _).eqSymm)
  have pos := le_trans Common.one_le_two hp
  refine word_ext pos hu (zero_lt_pw pos N) ?_
  rw [shf_zero]
  exact hall.allOpen.wk.impE .hyp0

theorem diag_belongs (p N s r k a : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] isUnit p a) :
    Γ ⊢[PRAAx] belongs p N s (diagonal p N s r k a) := by
  have hp := f.andE₁
  refine .andI (build_lt _ _ _ _ _ hp f.andE₂.andE₁) (permute_all _ _ _ _ hp ?_)
  unfold regular regularAt
  ipra_enter [hl,hu,h] with [hp,ha] using [subst_diagonal,subst_vanishes,subst_isUnit]
  exact trivial_kernel _ _ _ _ _ _ _ _ hp ha hl hu h

#print axioms trivial_kernel
#print axioms diag_belongs

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
