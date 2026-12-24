import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiGraphLabels

/-! # A Jacobi divisibility test using only graph size bounds

The same graph of one period is used for each individual place
and for one witness at a multiple of the preceding prime power.
The size bounds on its one-point extensions supply the labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses (graphBound graph_value)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M p k v a w c r y : PTm n}

theorem tests_of_graphs (V : PTm 2) (op : PTm 3) (G : PTm 2) (x : ZB)
    (hp : Γ ⊢[PRAAx] prime p)
    (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V (pw p (succ k)) w ≐ inst2 V zero w)
    (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (witness : Γ ⊢[PRAAx] graphBound V (pw p (succ k)) w r y)
    (miss : Γ ⊢[PRAAx] neg (r ≐ inst2 V zero w))
    (tests : Γ ⊢[PRAAx] graphTests V G x M (pw p (succ k)) v a w)
    (prod : Γ ⊢[PRAAx] principalProducts V op G q h M c a w) :
    Γ ⊢[PRAAx] primeZeros x q h M (pw p (succ k)) c v := by
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
  have labels := labels_of_graphs V op G x hm law period tests
  have rows := products_with_payload V op G (pairT (pw p (succ k)) v) prod
  have eq := (graph_value V witness).andE₂
  have detect : Γ ⊢[PRAAx] neg (inst2 V y w ≐ inst2 V zero w) :=
    .impI (miss.wk.impE (eq.wk.eqTrans .hyp0))
  exact (fixedProducts V op (coefficientProgram x) (withPayload G)).prime_zeros x hp hy
    (.andI law (.andI period detect))
    (family_of_products V op (coefficientProgram x) (withPayload G) x labels rows)

#print axioms tests_of_graphs

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
