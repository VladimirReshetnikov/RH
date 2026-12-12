import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexLattice

/-! Invert an arbitrary signed prime ratio at the literal outer
exponent. Both ratios are normalized rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (ratio subst_ratio)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_ratio (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ratio p a a ≐ scalarOne := by
  have d := pw_one_le (le_trans (le_succ_self one) hp.andE₁) a
  apply canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ d)
    (normalize_well_formed _ _ (le_refl one)) (normalize_preserves_value _ _ d)
    (normalize_preserves_value _ _ (le_refl one)) d (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  ring

theorem reciprocal (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (ratio p a b) (ratio p b a) ≐ scalarOne := by
  refine (TerminalIndexedRatio.add p a b b a hp).eqTrans ?_
  ipra_rw [add_comm b a] using [subst_ratio]
  exact cancel_ratio _ _ hp

theorem raise_ratio (p a b j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] power (ratio p a b) j ≐ ratio p (j*a) (j*b) := by
  ipra_induct_upto j (by trivial) using [subst_power,subst_ratio]
  · refine (power_zero _).eqTrans ?_
    ipra_rw [zero_mul a,zero_mul b] using [subst_ratio]
    exact (cancel_ratio _ _ hp).eqSymm
  · ipra_step [ih,_hi] with [hp] using [Fermat.subst_prime,subst_power,subst_ratio]
    refine (power_succ _ _).eqTrans ((multiply_congr ih (.eqRefl _)).eqTrans
      ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
    ipra_rw [succ_mul (var 0 : PTm (n+1)) (Syn.shift a),succ_mul (var 0 : PTm (n+1))
      (Syn.shift b)] using [subst_ratio]

theorem reciprocal_power (p j : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (power (scalar p (-a)) j) (power (scalar p a) j) ≐ scalarOne :=
  (multiply_congr (raise_ratio p a.neg a.pos j hp) (raise_ratio p a.pos a.neg j hp)).eqTrans
    (reciprocal p _ _ hp)

#print axioms reciprocal
#print axioms reciprocal_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
