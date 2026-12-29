import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticSplitting
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRadical

/-! # Splitting the ordinary trace tables at the chosen progression

The ordinary order ends in the quadratic factor of discriminant
−9239. Begin with this factor and adjoin the prime-power periods
in the order of the actual multiplication tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open Primes (prime)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder
open SpreadNeighborOrdinaryConductor (conductor odd)
open SpreadNeighborSplitChart (progression progression_factor progression_seed_square)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm n}

theorem quadratic_evaluated (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q)
    (split : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    EvaluatedOrder Γ p one quadratic :=
  evaluated_quadratic hp (by ipra_ring) (progression_factor hq split)
    (progression_seed_square hp hq split) quadratic_valid

private theorem odd_factor (j : ℕ) (hj : 2 ≤ j) (hp : Γ ⊢[PRAAx] prime p) :
    EvaluatedOrder Γ p (num (j+1)) (cyclotomic (num (j+1)) (num j) one) :=
  (evaluated_cyclotomic hp (num_le (a := 2) (b := j) hj) (le_refl one)
    (.eqRefl (num (j+1)))).congr (one_mul _)

theorem tables_evaluated (a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (base : EvaluatedOrder Γ p one quadratic) :
    EvaluatedOrder Γ p (conductor (succ a) b) (tables a b) := by
  have e11 : EvaluatedOrder Γ p (num 11) tail11 :=
    ((odd_factor 10 (by decide) hp).tensor base hp).congr (Common.mul_one_right _)
  have e7 := (odd_factor 6 (by decide) hp).tensor e11 hp
  have e5 := (odd_factor 4 (by decide) hp).tensor e7 hp
  have pos := pw_one_le (Γ := Γ) (num_le (a := 1) (b := 3) (by decide)) b
  have e3 := (evaluated_cyclotomic hp (le_refl two) pos (.eqRefl (num 3))).congr
    (pw_succ (num 3) b).eqSymm
  exact (evaluated_binary a hp).tensor (e3.tensor e5 hp) hp

theorem progression_period (hp : Γ ⊢[PRAAx] prime p)
    (split : Γ ⊢[PRAAx] rem p (progression q) ≐ one) : Γ ⊢[PRAAx] dvd q (pred p) := by
  have eq := (div_mod_eq p (progression q)).eqTrans (congrAdd (.eqRefl _) split)
  have factor := succ_inj ((prime_eq_succ_pred hp).eqSymm.eqTrans
    (eq.eqTrans (succ_eq_add_one _).eqSymm))
  refine dvd_of_multiple (k := two*two*num 9239*quo p (progression q)) (factor.eqTrans ?_)
  unfold progression
  ipra_ring

theorem tables_at_precision (a b k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le one q) (period : Γ ⊢[PRAAx] conductor (succ a) b ≐ q)
    (split : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let A := tables a b
    ∃ L, Γ ⊢[PRAAx] unitBasisEigenrow p k A.E A.a A.dim L :=
  (tables_evaluated a b hp (quadratic_evaluated hp hq split)).rows.at_split_prime k hp
    (dvd_congr_left period.eqSymm (progression_period hp split))

#print axioms quadratic_evaluated
#print axioms tables_evaluated
#print axioms progression_period
#print axioms tables_at_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
