import IPRADerivations.Algebra.FiniteSeries.FrobeniusSolution
import IPRADerivations.Algebra.FiniteSeries.WordOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! # A degree-d word table needs at most d Frobenius summands -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
theorem word_frobenius_cut (d U p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (wordLength d U) (wordBlock d U * pw p d) :=
  mul_le_mul_left _ (Valuation.lt_pw hp d)

theorem word_vanish_first (d U p F A : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) p F (wordLength d U) A)
    (ord : Γ ⊢[PRAAx] wordOrder d U p F A one) :
    Γ ⊢[PRAAx] jetVanish p F (wordLength d U) A (wordBlock d U) := by
  have h := word_order_vanish _ _ _ _ _ _ supp ord
  ipra_rw [Common.mul_one_right] at h using [subst_jetVanish]
  exact h

variable [ModularCoefficients]

theorem word_frobenius_solution (p F R S d U A k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hk : Γ ⊢[PRAAx] le one k)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) p F (wordLength d U) A)
    (ord : Γ ⊢[PRAAx] wordOrder d U p F A one) :
    let N := wordLength d U
    let Y := lacunary p F R S N A p k d zero
    let P := jetPower p F R S N
    Γ ⊢[PRAAx] jetVanish p F N Y (wordBlock d U) ⋏ (Y ≐ jetAdd p F N (P A one) (P Y (pw p k))) :=
  frobenius_solution _ _ _ _ _ _ _ _ _ hp hF hR hk (word_vanish_first _ _ _ _ _ supp ord)
    (word_frobenius_cut _ _ _ hp.andE₁)

#print axioms word_frobenius_cut
#print axioms word_vanish_first
#print axioms word_frobenius_solution

end LeanProofs.IPRA.Algebra.FiniteSeries
