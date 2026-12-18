import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Factors
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicTwists.Precision

/-!
# One torsion point for the whole product

Use slope 1/(4Cs₀), with s₀ bounding the number of factors apart
from the distinguished polynomial. The coefficient estimates cost
at most β+1/(4C). Joint specialization costs another 1/(4C) in
total. The resulting point lies below a level depending only on
the prime, s₀, C and an integer bound for β.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CyclotomicAverage (node level subst_level select subst_select same_denominator)
open CyclotomicTwists (denominator denominator_pos subst_denominator twice_pos add_halves)
open PrimePowerGauss (limit subst_limit denom)
open RationalCyclotomicLattice (action localValue)
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H A N F β s₀ C B : PTm n}

def auxiliary (p s₀ C B : PTm n) :=
  limit (denominator s₀ (two*C)) (p*(two*(two*C))) (succ B)
ipra_subst auxiliary [subst_limit,subst_denominator]

def height (p U m H A N F β s₀ C B : PTm n) :=
  let L := denominator s₀ (two*C)
  level polynomials p U m H N (parameters A F β L) (succ F) (two*(two*C)) L (succ B)
ipra_subst height [subst_level,subst_parameters,subst_denominator]

def column (p U m H A N F β s₀ C h : PTm n) :=
  select polynomials budgets p U m H h N (parameters A F β (denominator s₀ (two*C))) (succ F)
ipra_subst column [subst_select,subst_parameters,subst_denominator]

def total (A F β s₀ C : PTm n) :=
  valSum budgets (succ F) (parameters A F β (denominator s₀ (two*C)))
ipra_subst total [subst_valSum,subst_parameters,subst_denominator]

theorem total_le (A β : PTm n) (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (hf : Γ ⊢[PRAAx] le F s₀) :
    Γ ⊢[PRAAx] valLE (total A F β s₀ C) (valAdd β (CyclotomicTwists.half (two*C))) := by
  have hL := denominator_pos hs (twice_pos hC)
  refine valLE_trans (budget_sum A F β hL).andE₁ (valAdd_mono (valLE_refl _) ?_)
  refine valLE_valFin F _ one _ hL (twice_pos (twice_pos hC)) ?_
  unfold denominator
  ipra_le 𝔞 (two*(two*C))*sl hf

theorem total_cap (A : PTm n) (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (hf : Γ ⊢[PRAAx] le F s₀) (hb : Γ ⊢[PRAAx] valLE β (valFin B one)) :
    Γ ⊢[PRAAx] valLE (total A F β s₀ C) (valFin (succ B) one) := by
  have t := twice_pos (twice_pos hC)
  have e := valLE_valFin (Γ := Γ) one (two*(two*C)) one one t (le_refl _) (by ipra_le sl t)
  refine valLE_trans (total_le _ _ hs hC hf) (valLE_trans (valAdd_mono hb e)
    (valLE_trans (same_denominator _ _ (le_refl _)).andE₁ (valEq_of_eq ?_).andE₁))
  ipra_rw [show Γ ⊢[PRAAx] B+one ≐ succ B from by ipra_ring] using [subst_valFin]

theorem total_error (A β : PTm n) (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (hf : Γ ⊢[PRAAx] le F s₀) :
    Γ ⊢[PRAAx] valLE (valAdd (total A F β s₀ C) (CyclotomicTwists.half (two*C))) (valAdd β (CyclotomicTwists.half C)) :=
  valLE_trans (valAdd_mono (total_le _ _ hs hC hf) (valLE_refl _))
    (valLE_trans (valAdd_assoc _ _ _).andE₁ (valAdd_mono (valLE_refl _) (add_halves (twice_pos hC)).andE₁))

theorem specialize (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (hf : Γ ⊢[PRAAx] le F s₀) (hb : Γ ⊢[PRAAx] valLE β (valFin B one))
    (large : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) H)
    (v : Γ ⊢[PRAAx] family p U m H A N F β) :
    let h := height p U m H A N F β s₀ C B
    let i := column p U m H A N F β s₀ C h
    let P := product polynomials m N (parameters A F β (denominator s₀ (two*C))) (succ F)
      (node p U m H h i)
    Γ ⊢[PRAAx] lt h (auxiliary p s₀ C B) ⋏ integralRect p P m m ⋏
      valLE (localValue p U m H P) (valAdd β (CyclotomicTwists.half C)) := by
  have hL := denominator_pos hs (twice_pos hC)
  have t := targets_family hN hL v
  have n₁ := le_trans Common.one_le_two hN
  have e : Γ ⊢[PRAAx] le two (two*(two*C)) := by ipra_le 𝔞 two*sl (twice_pos hC)
  have q := CyclotomicAverage.specialize (r := one) (B := succ B) hp u n₁ e (le_refl _) hL large t (total_cap A hs hC hf hb)
  have b := q.andE₂.andE₁
  have y := q.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  let h := height p U m H A N F β s₀ C B
  have w := product_value (column p U m H A N F β s₀ C h) hp u dim (le_of_lt (lt_of_lt_of_le b large))
    n₁ t (central_family _ v)
  exact .andI b (.andI w.andE₁ (valLE_trans w.andE₂.andE₂.andE₁
    (valLE_trans y (total_error A β hs hC hf))))

#print axioms total_le
#print axioms total_cap
#print axioms total_error
#print axioms specialize

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
