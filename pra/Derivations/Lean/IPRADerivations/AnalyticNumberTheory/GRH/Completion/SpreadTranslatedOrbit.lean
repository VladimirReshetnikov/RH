import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPermutationEquality

/-! Each left translate gives exactly the same sum of squared
correlations. The bounded inverse is only used on the translate
index, before the final summation over the source columns. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedUnitary

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qnormSq subst_qnormSq)
open RationalArgmin (rationalLE subst_rationalLE reflexive)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)
open SpreadGramEntries (Coordinates)
open SpreadGramExchange (mass)
open SpreadGramCovariance (normBody data subst_data regroup)
open SpreadGramPermutation (window window_eq permuted_eq windows_eq)
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedTable (panel subst_panel panel_at reference reference_at compare_norm index productAt
  translate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recorded (X : Coordinates) (T : PTm 3) (G L d y R : PTm n) :=
  (succ (fstT y) ≐ G) ⋏ (target y ≐ L) ⋏ (fstT (sndT y) ≐ d) ⋏ le one R ⋏
    panel X T G L d (pairT zero y) y R

ipra_subst recorded

variable (X : Coordinates) (T : PTm 3) (p inv U : PTm 2) (G L d y R : PTm n)
  (r : Γ ⊢[PRAAx] recorded X T G L d y R)

include r

theorem scalar (g i h j : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (hi : Γ ⊢[PRAAx] lt i d) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j d)
    (f : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (e : Γ ⊢[PRAAx] step T p U G L d g y) :
    Γ ⊢[PRAAx] inst2 (normBody X) ((g*d+i)*(G*d)+(h*d+j)) (data G d L (pairT zero y)) ≐
      inst2 (reference X) (i*(G*d)+(inst2 p h (pairT g y)*d+j)) y := by
  unfold recorded at r
  ipra_rcases r as ⟨hG,hL,hd,hR,rows⟩
  have hp := (bounded_left_inverse_at _ _ _ _ _ f hh).andE₁
  have h0 : Γ ⊢[PRAAx] lt zero G := le_trans (Common.one_le_succ _) hg
  have a := panel_at _ _ _ _ _ _ _ _ _ rows hg
  have b := panel_at _ _ _ _ _ _ _ _ _ rows hh
  have c := panel_at _ _ _ _ _ _ _ _ _ rows h0
  have d' := panel_at _ _ _ _ _ _ _ _ _ rows hp
  refine Prf.eqTrans ?_ (reference_at X G L d i _ j y hG hL hd).eqSymm
  refine le_antisymm (compare_norm X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d' hR hi hj hh hp
    (transported T p U _ _ _ _ _ _ _ _ e hi hh hj))
    (compare_norm X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c d' a b hR hi hj hp hh ?_)
  have t := e.andE₂.andE₂
  have z : Γ ⊢[PRAAx] carries T U L d g h (inst2 p h (pairT g y)) y := by
    ipra_elim t at h with [hh] using [permutes,subst_carries]
  ipra_rw [moved _ _ _ _ _ _ _ _ _ e.andE₁ e.andE₂.andE₁ z hi hj] using [subst_qnormSq,subst_rationalLE]
  exact reflexive _

theorem columns (g i h : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (hi : Γ ⊢[PRAAx] lt i d) (hh : Γ ⊢[PRAAx] lt h G)
    (f : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (e : Γ ⊢[PRAAx] step T p U G L d g y) :
    Γ ⊢[PRAAx] window (normBody X) d (g*(d*(G*d))+i*(G*d)+h*d) (data G d L (pairT zero y)) ≐
      window (reference X) d (i*(G*d)+inst2 p h (pairT g y)*d) y := by
  apply window_eq
  ipra_enter [hj] with [r,hg,hi,hh,f,e] using [subst_recorded,subst_data,subst_boundedLeftInverse,subst_step]
  have q := scalar X T p inv U _ _ _ _ _ r _ _ _ _ hg hi hh hj f e
  exact (congrInst2 _ (by ipra_ring) (.eqRefl _)).eqTrans
    (q.eqTrans (congrInst2 _ (by ipra_ring) (.eqRefl _)))

theorem packet (g : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (f : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (e : Γ ⊢[PRAAx] step T p U G L d g y) :
    Γ ⊢[PRAAx] window (normBody X) (d*(G*d)) (g*(d*(G*d))) (data G d L (pairT zero y)) ≐
      ap2 (sumF (reference X)) (d*(G*d)) y := by
  apply windows_eq
  ipra_enter [hi] with [r,hg,f,e] using [subst_recorded,subst_data,subst_boundedLeftInverse,subst_step]
  apply permuted_eq _ _ p inv _ _ _ _ _ _ _ f
  ipra_enter [hh] with [r,hg,hi,f,e] using [subst_recorded,subst_data,subst_boundedLeftInverse,subst_step]
  exact columns X T p inv U _ _ _ _ _ r _ _ _ hg hi hh f e

theorem orbit (e : Γ ⊢[PRAAx] action T p inv U G L d y) :
    Γ ⊢[PRAAx] mass X true (G*d) L (pairT zero y) ≐ G*ap2 (sumF (reference X)) (d*(G*d)) y := by
  refine (regroup X G d L _).eqTrans (Prf.eqTrans ?_ (sum_const_param _ _))
  apply sum_congr_bounded
  ipra_enter [hg] with [r] using [subst_data,subst_recorded]
  have h := e.allOpen.wk.impE hg
  exact (BlockSum.blk_at _ _ _ _).eqTrans (packet X T p inv U _ _ _ _ _ r _ hg h.andE₁ h.andE₂)

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedUnitary
