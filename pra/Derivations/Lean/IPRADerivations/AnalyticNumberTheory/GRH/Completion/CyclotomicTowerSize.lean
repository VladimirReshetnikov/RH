import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleConductor
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.DyadicPolynomialBound
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder

/-! A twelfth-power bound for the full conductor, allowing an
arbitrary prescribed multiplier. The dyadic threshold absorbs the
linear growth of the ternary period and the constants in the near
rank estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSize

open_ipra
open LeanProofs.IPRA.Analysis.RationalNonnegativePowerOrder (natural_power_order_reflect)
open PrimeRemainderAdmissibleRanks (fieldExponent nearRank placePeriod admissible_rank_bounds place_period_bounds)
open PrimeRemainderAdmissibleConductor (conductor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def floor (d t : PTm n) :=
  DyadicPolynomialBound.threshold (num 4*(num 243*d*t*pw (num 4) (num 11))) (num 11)

ipra_subst floor [DyadicPolynomialBound.threshold]

theorem field_bound (x : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw two (fieldExponent x)) (pw (num 4*x) (num 11)) := by
  have ranks := admissible_rank_bounds x hx
  have square := ranks.andE₂.andE₁
  have power := ranks.andE₂.andE₂.andE₂.andE₂
  let m := nearRank x
  have a : Γ ⊢[PRAAx] pw (m*m) (num 11) ≐ pw m (num 22) :=
    (congrAp2 powF (.eqRefl _) (Common.pw_two m).eqSymm).eqTrans
      ((pw_pow m two (num 11)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl m)))
  exact le_congr (a.eqTrans power.eqSymm) (.eqRefl _) (pw_le_pw (num 11) square)

private theorem cancel_four {a b : PTm n} (h : Γ ⊢[PRAAx] le (num 4*a) (num 4*b)) :
    Γ ⊢[PRAAx] le a b :=
  .orE (lt_or_le b a) (le_lt_absurd _ h.wk (Order.mul_lt_mul_left (by ipra_pos) Prf.hyp0)) Prf.hyp0

theorem absorb (d t x : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (h : Γ ⊢[PRAAx] le (floor d t) (fieldExponent x)) :
    Γ ⊢[PRAAx] le (num 243*d*t*pw (num 4) (num 11)*fieldExponent x) x := by
  have p := DyadicPolynomialBound.dominates _ _ _ h
  have q := natural_power_order_reflect _ _ _ (by ipra_pos) (le_trans p (field_bound x hx))
  exact cancel_four (le_congr (mul_assoc _ _ _) (.eqRefl _) q)

theorem upper (d t x : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (hs : Γ ⊢[PRAAx] le one (fieldExponent x))
    (h : Γ ⊢[PRAAx] le (floor d t) (fieldExponent x)) :
    Γ ⊢[PRAAx] le (conductor d x*t) (pw x (num 12)) := by
  have a := (place_period_bounds _ hs).andE₂
  have b := le_congr (.eqRefl _) (pw_mul_bases _ _ _) (field_bound x hx)
  have c := mul_le_mul_left (num 3*d*t) (Common.mul_le_mul a b)
  have u := mul_le_mul_left (pw x (num 11)) (absorb d t x hx h)
  unfold conductor
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring) c)
    (le_congr (.eqRefl _) (pw_succ x (num 11)).eqSymm u)

#print axioms field_bound
#print axioms absorb
#print axioms upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSize
