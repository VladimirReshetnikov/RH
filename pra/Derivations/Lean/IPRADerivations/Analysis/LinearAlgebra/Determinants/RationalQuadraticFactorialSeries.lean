import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalQuadraticFactorialProduct
import IPRADerivations.Core.EvalTactics

/-! # Cauchy products of rational Taylor series with quadratic denominators

Each factor is given by a coefficient program and its auxiliary input.
Only the prefixes through the requested degree are used. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.Analysis.RationalQuadraticFactorial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalArithmetic (multiply subst_multiply)
open RationalPrimeIntegralSum (integral_of_scaled_terms)
open GaussianRationalSyntheticBounds (subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def through (f : PTm 2) (p d x : PTm n) := Fm.all (le (var 0) (Syn.shift d) ⟶
  admissible (Syn.shift p) (var 0) (inst2 f (var 0) (Syn.shift x)))
ipra_subst through [Syn.subst_shift,Syn.shift_subst]

theorem through_at (f : PTm 2) (p d x i : PTm n) (h : Γ ⊢[PRAAx] through f p d x)
    (hi : Γ ⊢[PRAAx] le i d) : Γ ⊢[PRAAx] admissible p i (inst2 f i x) :=
  .impE (by ipra_simpa_inst [Fm.subst_imp,subst_le,subst_admissible,subst_inst2] using h.allE i) hi

def convolutionBody (f g : PTm 2) : PTm 2 :=
  let t := sndT (var 1)
  multiply (inst2 f (var 0) (fstT t)) (inst2 g (monus (fstT (var 1)) (var 0)) (sndT t))

def convolution (f g : PTm 2) (d x y : PTm n) :=
  RationalFiniteSum.sum (convolutionBody f g) (succ d) (pairT d (pairT x y))
ipra_subst convolution [RationalFiniteSum.subst_sum]

theorem convolution_term (f g : PTm 2) (i d x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (convolutionBody f g) i (pairT d (pairT x y)) ≐
      multiply (inst2 f i x) (inst2 g (monus d i) y) := by
  ipra_eval [convolutionBody,subst_multiply,subst_inst2]
  change Γ ⊢[PRAAx] multiply (inst2 f i (fstT (sndT (pairT d (pairT x y)))))
    (inst2 g (monus (fstT (pairT d (pairT x y))) i) (sndT (sndT (pairT d (pairT x y))))) ≐ _
  ipra_rw [snd_pair,fst_pair,fst_pair,snd_pair] using [subst_multiply,subst_inst2]

theorem admissible_convolution (f g : PTm 2) (p d x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] through f p d x) (hg : Γ ⊢[PRAAx] through g p d y) :
    Γ ⊢[PRAAx] admissible p d (convolution f g d x y) := by
  apply integral_of_scaled_terms _ _ _ _ _ hp
  ipra_enter [hi] with [hp,hf,hg] using [subst_prime,subst_through,subst_natCode,subst_quadraticFactorial]
  have h := Order.le_of_lt_succ hi
  have e := admissible_mul _ _ _ _ _ hp (through_at f _ _ _ _ hf h)
    (through_at g _ _ _ _ hg (Common.monus_le_self _ (var 0)))
  ipra_rw [(eq_add_of_le h).eqSymm] at e using [subst_admissible]
  ipra_rw [convolution_term] using [RationalDeterminantPrimeIntegral.subst_integral,subst_multiply]
  exact e

#print axioms through_at
#print axioms convolution_term
#print axioms admissible_convolution

end LeanProofs.IPRA.Analysis.RationalQuadraticFactorial
