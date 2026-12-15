import IPRADerivations.Algebra.DividedPowers.DerivativeConvolution
import IPRADerivations.Algebra.DividedPowers.WeightHom
import IPRADerivations.Algebra.DividedPowers.WeightedPower
import IPRADerivations.Foundations.SequenceEntries

/-! # The factorial weights take the binomial product to the Cauchy product

At row i this map multiplies by the residue of p^i/i!. Its effect
on products follows from the pairwise weight identity. No inversion
of the factorial in the coefficient packet is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1690000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.ExponentialScalar
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

def derivativeFactor : PTm 2 :=
  weight (fstT (var 1)) (sndT (var 1)) (var 0 + var 0) (var 0)

theorem derivative_factor_at (p k i : PTm n) :
    Γ ⊢[PRAAx] inst2 derivativeFactor i (pairT p k) ≐ weight p k (i+i) i := by
  ipra_eval [derivativeFactor,subst_weight]

theorem derivative_factor_initial (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) :
    Γ ⊢[PRAAx] inst2 derivativeFactor zero (pairT p k) ≐ one := by
  refine (derivative_factor_at _ _ _).eqTrans ?_
  ipra_rw [zero_add] using [subst_weight]
  exact weight_unit _ _ hp hq

variable [Coefficients]

def derivativeMap (p k F N X : PTm n) :=
  jetWeights derivativeFactor (pw p k) F N (pairT p k) X
omit [Coefficients] in
ipra_subst derivativeMap [subst_jetWeights,pw]

theorem derivative_map_at (p k F N X i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (derivativeMap p k F N X) i ≐
      coeffScale (pw p k) F (weight p k (i+i) i) (entry X i) := by
  refine (jet_weights_at derivativeFactor _ _ _ _ _ _ hi).eqTrans ?_
  ipra_rw [derivative_factor_at] using [subst_coeffScale]

private theorem derivative_map_prefix (p k F N X m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
        (inst2 jetEntry (var 0) (Syn.shift X)) ≐
      inst2 jetEntry (var 0) (Syn.shift (derivativeMap p k F N X))) := by
  ipra_enter [hi] with [hm] using [subst_derivativeMap]
  exact (scalar_right_congr _ _ _ (jet_entry _ _)).eqTrans
    ((jet_entry _ _).eqTrans (derivative_map_at _ _ _ _ _ _ (lt_of_le_of_lt hi hm))).eqSymm

variable [ModularCoefficients]

theorem derivative_map_mul (p k F R S N X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p k
    let W := derivativeMap p k F N
    Γ ⊢[PRAAx] W (tableMul q F R S N X Y) ≐ jetMul q F R S N (W X) (W Y) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] with [hp,hF] using [subst_derivativeMap,subst_tableMul,subst_jetMul,subst_prime,pw]
  refine (derivative_map_at _ _ _ _ _ _ hm).eqTrans (Prf.eqTrans ?_ (jet_mul_at _ _ _ _ _ _ _ _ hm).eqSymm)
  refine (scalar_right_congr _ _ _ (table_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  exact derivative_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF
    (derivative_map_prefix _ _ _ _ _ _ hm) (derivative_map_prefix _ _ _ _ _ _ hm)

theorem derivative_product (p k D R S N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] weightsMultiplicative derivativeFactor (pw p k) D R S N (pairT p k) := by
  unfold weightsMultiplicative
  ipra_enter [] with [hp,hD] using [subst_weightProduct,subst_prime,pw]
  ipra_enter [] with [hp,hD] using [subst_weightProduct,subst_prime,pw]
  exact derivative_map_mul _ _ _ _ _ _ _ _ hp hD

#print axioms derivative_factor_at
#print axioms derivative_factor_initial
#print axioms derivative_map_at
#print axioms derivative_map_mul

#print axioms derivative_product

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
