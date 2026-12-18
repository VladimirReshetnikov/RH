import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedLocal

/-! Successive signed charges act by the actual ratio of prime
powers. The one-time loss v is retained unchanged at each step. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRatio

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (ratio)
open RationalRepresentations (represents_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add (p a b c d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (ratio p a b) (ratio p c d) ≐ ratio p (a+c) (b+d) := by
  have h := le_trans (le_succ_self one) hp.andE₁
  have prod := represents_multiply (ratio p a b) (ratio p c d) (ZT.ofNat (pw p a))
    (ZT.ofNat (pw p c)) _ _ (normalize_preserves_value _ _ (pw_one_le h b))
    (normalize_preserves_value _ _ (pw_one_le h d))
  have hd := pw_one_le h (b+d)
  apply canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (normalize_well_formed _ _ hd) prod
    (normalize_preserves_value _ _ hd) (Common.one_le_mul _ _ (pw_one_le h b) (pw_one_le h d)) hd
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq (pw_add (Γ := Γ) p a c),natEq (pw_add (Γ := Γ) p b d)]
  ipra_simps

def clock (p a b v j : PTm n) := ratio p (j*a+zero*b+v) (j*b+zero*a+zero)
ipra_subst clock

theorem start (p a b v : PTm n) :
    Γ ⊢[PRAAx] clock p a b v zero ≐ ratio p v zero := by
  unfold clock
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,show Γ ⊢[PRAAx] zero*a+zero*b+v ≐ v by ipra_ring,
      show Γ ⊢[PRAAx] zero*b+zero*a+zero ≐ zero by ipra_ring]

theorem step (p a b v j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qmul (embed (ratio p a b)) (embed (clock p a b v j)) ≐ embed (clock p a b v (succ j)) := by
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ((add _ _ _ _ _ hp).eqTrans ?_))
  unfold clock
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,show Γ ⊢[PRAAx] a+(j*a+zero*b+v) ≐ succ j*a+zero*b+v by ipra_ring,
      show Γ ⊢[PRAAx] b+(j*b+zero*a+zero) ≐ succ j*b+zero*a+zero by ipra_ring]

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRatio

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
    Γ ⊢[PRAAx] multiply (power (ratio p a.neg a.pos) j) (power (ratio p a.pos a.neg) j) ≐ scalarOne :=
  (multiply_congr (raise_ratio p a.neg a.pos j hp) (raise_ratio p a.pos a.neg j hp)).eqTrans
    (reciprocal p _ _ hp)

#print axioms reciprocal
#print axioms reciprocal_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

namespace LeanProofs.IPRA.Analysis.RationalRatioPowers

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRatio
  (add clock subst_clock start step)
export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
  (cancel_ratio reciprocal raise_ratio reciprocal_power)

end LeanProofs.IPRA.Analysis.RationalRatioPowers
