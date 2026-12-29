import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitNewton
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitLevel

/-! Read both congruences and the progression multiplier at the same prime used by the cyclotomic chart. The resulting radical is an integral representative of √(−9239) modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 265000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
variable {d t E : PTm n}

def multiplier (p q : PTm n) := two*q*quo p (progression q)
def radical (p q : PTm n) := lift p (num 9239) (multiplier p q) (seed p)

ipra_subst progression
ipra_subst multiplier [subst_progression]
ipra_subst residue [Foundations.BoundedReflection.wit]
ipra_subst seed [subst_residue,DiophantineNumberTheory.FermatTwoSquares.rt,Foundations.BoundedReflection.wit]
ipra_subst radical [subst_lift,subst_seed,subst_multiplier]

theorem progression_large (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (num 9239) (progression q) := by
  unfold progression
  ipra_le! with [hq]

theorem above_disc (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] lt (num 9239) p := by
  have e := progression_large hq
  have r : Γ ⊢[PRAAx] le two (progression q) := by ipra_le! with [e]
  ipra_cases (lt_or_le p (progression q)) as [small,large] with [hp,a,r,e]
  · have z := (Euler.rem_small r small).eqSymm.eqTrans a
    exact .botE _ (lt_irrefl one _ (le_congr (.eqRefl _) z hp.andE₁))
  exact lt_of_lt_of_le e large

theorem progression_factor (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] p ≐ two * num 9239 * multiplier p q + one := by
  have h : Γ ⊢[PRAAx] le one (progression q) := by ipra_le! with [progression_large hq]
  refine (div_mod_at (x := p) (Common.pos_of_one_le h)).andE₁.eqTrans
    ((congrAdd (.eqRefl _) a).eqTrans ?_)
  unfold multiplier progression
  ipra_ring

theorem progression_seed_square (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] dvd p (seed p*seed p + num 9239) := by
  have h : Γ ⊢[PRAAx] le one (progression q) := by ipra_le! with [progression_large hq]
  have u := Common.pos_of_one_le h
  have b : Γ ⊢[PRAAx] le two (two*two) := by ipra_le!
  have c := (disc_prime (Γ := Γ)).andE₁
  have e : Γ ⊢[PRAAx] progression q ≐ num 9239*(two*two*q) := by unfold progression; ipra_ring
  have h4 := (Division.rem_rem_of_mul (x := p) (Common.pos_of_two_le b) u
    (show Γ ⊢[PRAAx] progression q ≐ two*two*(num 9239*q) from .eqRefl _)).eqSymm.eqTrans
      ((congrAp2 remF a (.eqRefl _)).eqTrans (Euler.rem_small b b))
  have hD := (Division.rem_rem_of_mul (x := p) (Common.pos_of_two_le c) u e).eqSymm.eqTrans
    ((congrAp2 remF a (.eqRefl _)).eqTrans (Euler.rem_small c c))
  exact seed_square hp h4 hD (above_disc hp hq a)

theorem radical_square (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] dvd (p*p) (radical p q*radical p q + num 9239) :=
  lifted_square (prime_eq_succ_pred hp) (progression_factor hq a) (progression_seed_square hp hq a)

#print axioms progression_seed_square

#print axioms radical_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
