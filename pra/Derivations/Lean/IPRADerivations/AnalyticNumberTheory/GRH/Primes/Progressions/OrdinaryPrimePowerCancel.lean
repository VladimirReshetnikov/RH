import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerColors

/-! Cancel the common powers in the collision, including the
case where both denominators have the same exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponent_mono (p q i j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (ij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (exponent p q i) (exponent p q j) := by
  have a := (exponent_bounds _ _ i hp hq h).andE₂.andE₁
  have b := (exponent_bounds _ _ j hp hq h).andE₂.andE₂
  have c := le_trans a (pw_le_pw_exp hp ij)
  have u := le_trans hp h
  ipra_cases (lt_or_le (exponent p q j) (exponent p q i)) as [bad,ok] with [b,c,u]
  · have d := pw_le_pw_exp u bad
    ipra_rw [pw_succ] at d
    exact le_lt_absurd _ (le_trans d c) b
  · exact ok

private theorem factor (p i j : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] pw p j ≐ pw p i * pw p (monus j i) :=
  (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add _ _ _)

theorem cancel_powers (p q H i j u v : PTm n)
    (ij : Γ ⊢[PRAAx] le i j) (uv : Γ ⊢[PRAAx] le u v)
    (a : Γ ⊢[PRAAx] lt (H*(pw p i*pw q v)) (succ H*(pw p j*pw q u)))
    (b : Γ ⊢[PRAAx] lt (H*(pw p j*pw q u)) (succ H*(pw p i*pw q v))) :
    let x := pw p (monus j i)
    let y := pw q (monus v u)
    Γ ⊢[PRAAx] lt (H*x) (succ H*y) ⋏ lt (H*y) (succ H*x) := by
  ipra_rw [factor _ _ _ ij,factor _ _ _ uv] at a
  ipra_rw [factor _ _ _ ij,factor _ _ _ uv] at b
  intro x y
  refine .andI (Order.lt_of_mul_lt_mul_left (c := pw p i*pw q u) ?_)
    (Order.lt_of_mul_lt_mul_left (c := pw p i*pw q u) ?_)
  · exact lt_congr (by ipra_ring) (by ipra_ring) b
  · exact lt_congr (by ipra_ring) (by ipra_ring) a

#print axioms exponent_mono
#print axioms cancel_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
