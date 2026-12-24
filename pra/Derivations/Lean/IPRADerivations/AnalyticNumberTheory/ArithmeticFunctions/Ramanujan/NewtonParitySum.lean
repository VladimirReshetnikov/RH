import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonAdjugateParity
import IPRADerivations.Foundations.SingleIndexSums

/-! # Evaluating a signed sum against the parity delta

Each indicator selects one entry. The evaluation also holds when
the two positions coincide at modulus two. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open LeanProofs.IPRA.Foundations.SingleIndexSums (delta delta_at delta_sum)
open LeanProofs.IPRA.Foundations.SignedSumDifference (sum_step)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i : PTm n}

theorem reflected_eqb {a : PTm n} (ha : Γ ⊢[PRAAx] le a N) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] eqb a (monus N i) ≐ eqb (monus N a) i := by
  ipra_cases (eq_or_ne a (monus N i)) as [hit,miss] with [ha,hi]
  · have hit' := (congrMonus (.eqRefl N) hit).eqTrans (Common.monus_monus_of_le hi)
    exact (eqb_of_eq hit).eqTrans (eqb_of_eq hit').eqSymm
  · refine (eqb_of_ne miss).eqTrans (eqb_of_ne (.impI (miss.wk.impE ?_))).eqSymm
    exact (Common.monus_monus_of_le ha.wk).eqSymm.eqTrans (congrMonus (.eqRefl N) .hyp0)

private theorem parity_term (y : ZB) (e z : PTm n) {u : ZT n}
    (hn : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] ZT.eq u (parityDelta N e i * y.val i z)) :
    Γ ⊢[PRAAx] ZT.eq u ((delta y).val i (pairT one z) +
      -(sign e) * (delta y).val i (pairT (monus N one) z)) := by
  ipra_lc [parityDelta] ZT.toZ_eq h - delta_at (Γ := Γ) y one i z +
    ZT.toZ Γ (sign e) * (delta_at (Γ := Γ) y (monus N one) i z -
      ZT.toZ Γ (y.val i z) * natEq (reflected_eqb hn hi))

theorem sum_parity_delta (f y : ZB) (e x z : PTm n)
    (hN : Γ ⊢[PRAAx] le two N)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x))
        (parityDelta (Syn.shift N) (Syn.shift e) (var 0) * y.val (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (y.val one z - sign e * y.val (monus N one) z) := by
  have step := sum_step (Γ := Γ) f (delta y) (delta y) N x (pairT one z)
    (pairT (monus N one) z) (-(sign e)) (by
      ipra_enter [hi] with [hN] using [subst_sign,subst_pairT,ZT.subst_neg]
      exact parity_term y _ _ (le_trans Common.one_le_two hN) (le_of_lt hi)
        (row.allOpen.wk.impE hi))
  have last := Common.monus_succ_lt N zero (le_trans Common.one_le_two hN)
  rw [delta_sum y N one z hN,delta_sum y N (monus N one) z last] at step
  ipra_lc step

#print axioms reflected_eqb
#print axioms sum_parity_delta

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
