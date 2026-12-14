import IPRADerivations.Algebra.FiniteSeries.Blocks

/-! # Splitting the first summand from a shifted family of finite series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first entry can be unreduced. Absorb the initial zero of its
one-term sum into the remaining sum, which is already reduced. -/
theorem jet_sum_head (f g : PTm 2) (q F N T x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      inst2 f (succ (var 0)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetSum f q F N (succ T) x ≐
      jetAdd q F N (inst2 f zero x) (jetSum g q F N T y) := by
  have tail : Γ ⊢[PRAAx] jetSum (offB f) q F N T (pairT one x) ≐ jetSum g q F N T y := by
    refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
    ipra_enter [hi]
    refine (inst2_offB_pair _ _ _ _).eqTrans (Prf.eqTrans ?_ (step.allOpen.wk.impE hi))
    exact congrInst2 _ (by ipra_ring) (.eqRefl _)
  have e : Γ ⊢[PRAAx] succ T ≐ one + T := by ipra_ring
  have start : Γ ⊢[PRAAx] jetSum f q F N (succ T) x ≐ jetSum f q F N (one+T) x := by
    ipra_rw [e] using [subst_jetSum]
  have head := (jet_sum_succ (Γ := Γ) f q F N zero x).eqTrans
    ((jet_add_congr _ _ _ (jet_sum_zero _ _ _ _ _) (.eqRefl _)).eqTrans (jet_add_comm _ _ _ _ _))
  refine start.eqTrans ((jet_sum_split _ _ _ _ _ _ _ hq).eqTrans ?_)
  refine (jet_add_congr _ _ _ head tail).eqTrans ((jet_add_assoc _ _ _ _ _ _ hq).eqTrans ?_)
  exact jet_add_congr _ _ _ (.eqRefl _)
    ((jet_add_comm _ _ _ _ _).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq))

/-- Keep the same summation bound when the last term is out of range. -/
theorem jet_sum_shift (f g : PTm 2) (q F N T x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (last : Γ ⊢[PRAAx] inst2 f T x ≐ jetZero q F N)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      inst2 f (succ (var 0)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetSum f q F N T x ≐
      jetAdd q F N (inst2 f zero x) (jetSum g q F N T y) := by
  have pad := (jet_sum_succ (Γ := Γ) f q F N T x).eqTrans
    ((jet_add_congr _ _ _ (.eqRefl _) last).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq))
  exact pad.eqSymm.eqTrans (jet_sum_head _ _ _ _ _ _ _ _ hq step)

#print axioms jet_sum_head
#print axioms jet_sum_shift

end LeanProofs.IPRA.Algebra.FiniteSeries
