import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPointTrace

/-! Sum the traces over the split places. A single nonzero
coordinate gives its residue. If all places have disjoint
supports, the sum vanishes even for an empty list of places. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (args subst_args indicator)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def onePoint (p N s a b t r c x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    placePoint (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) (var 0)
      (Syn.shift r) (Syn.shift c) (eqb (Syn.shift t) (var 0)*Syn.shift x))

ipra_subst onePoint [Syn.subst_shift,Syn.shift_subst]

theorem at_one_point (p N s a b t r c x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt t s) (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (h : Γ ⊢[PRAAx] onePoint p N s a b t r c x) :
    Γ ⊢[PRAAx] tracePair p N s a b ≐ rem x p := by
  refine Prf.eqTrans ?_ (congrAp2 remF (sum_delta (var 1) (x := x) ht) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hl] with [hp,hr,hc] using [subst_product]
  ipra_rw [trace_at,indicator] using [subst_diagonalSum]
  exact at_place_point _ _ _ _ _ _ _ _ _ hp hl hr hc (h.allOpen.wk.impE hl)

theorem at_no_point (p N s a b : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] onePoint p N s a b zero zero zero zero) :
    Γ ⊢[PRAAx] tracePair p N s a b ≐ zero := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  refine Prf.eqTrans ?_ ((congrAp2 remF (sum_zeroB s a) (.eqRefl p)).eqTrans (rem_zero p))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hl] with [hp,hn] using [subst_product]
  rw [SumTactics.inst2_zero]
  ipra_rw [trace_at] using [subst_diagonalSum]
  have a := h.allOpen.wk.impE hl
  simp only [SumTactics.shift_zero] at a
  exact (at_place_point _ _ _ _ _ _ _ _ _ hp hl hn hn a).eqTrans
    (congrAp2 remF (mul_zero _) (.eqRefl _))

#print axioms at_one_point
#print axioms at_no_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
