import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.SpreadSplitRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassCancellation

/-! Average over permutations whose parameter is independent of
the summand data. The direction may depend on a failed test,
while the original function remains unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (row rowFirst columnFirst)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalPermutationSum (range_at inverse_at)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open TwistThetaFejerWeightedErrors (scaled_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbit (T P : PTm 2) : PTm 3 :=
  inst2 T (inst2 P (var 1) (pairT (var 0) (fstT (var 2)))) (sndT (var 2))

def motions (P Q : PTm 2) (V p w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift p) ⟶
    contract P Q (Syn.shift V) (pairT (var 0) (Syn.shift w)))

ipra_subst motions [Syn.subst_shift,Syn.shift_subst]

theorem orbit_at (T P : PTm 2) (j i w t : PTm n) :
    Γ ⊢[PRAAx] inst3 (orbit T P) j i (pairT w t) ≐ inst2 T (inst2 P i (pairT j w)) t := by
  simp only [orbit,inst3,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrInst2 _ (congrInst2 _ (.eqRefl _) (congrPairT (.eqRefl _) (fst_pair _ _))) (snd_pair _ _)

theorem orbit_row (T P Q : PTm 2) (V j w t : PTm n)
    (h : Γ ⊢[PRAAx] contract P Q V (pairT j w)) :
    Γ ⊢[PRAAx] row (orbit T P) j V (pairT w t) ≐ sum T V t := by
  unfold contract at h
  ipra_rcases h as ⟨r,s,l,k⟩
  have m : Γ ⊢[PRAAx] slots P Q V V (pairT j w) := by
    unfold slots
    refine .andI ?_ ?_
    · ipra_enter [hi] with [r,l] using [subst_boundedRange,subst_inverseLaw]
      exact .andI (range_at _ _ _ _ r hi) (inverse_at _ _ _ _ _ l hi)
    · ipra_enter [hi] with [k] using [subst_inverseLaw]
      exact .impI (inverse_at _ _ _ _ _ k hi).wk
  refine Prf.eqTrans ?_ (restrict_sum T P Q V V (pairT j w) t m ?_)
  · ipra_qsum_congr [hi]
    exact (orbit_at _ _ _ _ _ _).eqTrans (selected_at _ _ _ _ _).eqSymm
  · unfold vanishesOff
    ipra_enter [hi,ho] with [s] using [subst_boundedRange]
    exact lt_irrefl _ _ (le_trans (range_at _ _ _ _ s hi) ho)

theorem orbit_zero (T P Q : PTm 2) (V p w t : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] motions P Q V p w)
    (v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift V) ⟶
      GaussianRationalFubini.column (orbit T P) (var 0) (Syn.shift p)
        (pairT (Syn.shift w) (Syn.shift t)) ≐ qzero)) :
    Γ ⊢[PRAAx] sum T V t ≐ qzero := by
  have r : Γ ⊢[PRAAx] rowFirst (orbit T P) p V (pairT w t) ≐ sum constantBody p (sum T V t) := by
    ipra_qsum_congr [hj] using [subst_sum]
    exact orbit_row _ _ Q _ _ _ _ (h.allOpen.wk.impE hj)
  have c : Γ ⊢[PRAAx] columnFirst (orbit T P) p V (pairT w t) ≐ qzero := by
    ipra_qsum_zero [hi]
    exact v.allOpen.wk.impE hi
  have e := ((constant_sum _ _).eqSymm.eqTrans r.eqSymm).eqTrans
    ((GaussianRationalFubini.fubini _ _ _ _).eqTrans c)
  exact (scaled_constant _ _ hp (sum_canonical _ _ _)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _))

#print axioms orbit_row
#print axioms orbit_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
