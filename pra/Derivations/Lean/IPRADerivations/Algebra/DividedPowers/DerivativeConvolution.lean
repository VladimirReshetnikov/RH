import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Algebra.DividedPowers.DerivativeWeights

/-! Convert a derivative product to a Cauchy product.

At each order i the weight clears the factorial using twice the order
as clearing degree. The product law for these weights absorbs the
binomial multiplicity modulo p^k without cancelling a factorial.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)

variable [Coefficients] [ModularCoefficients]

theorem derivative_pair (p k F R S A B m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i m) :
    let q := pw p k
    let j := monus m i
    Γ ⊢[PRAAx] coeffScale q F (weight p k (m+m) m)
      (coeffScale q F (binom m i) (coeffMul q F R S A B)) ≐
      coeffMul q F R S (coeffScale q F (weight p k (i+i) i) A)
        (coeffScale q F (weight p k (j+j) j) B) := by
  intro q j
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have e := weight_product p k i j hp
  ipra_rw [(eq_add_of_le hi).eqSymm] at e using [subst_weight,binom,bden,fact,rem]
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (coeff_scale_product _ _ _ _ _ _ _ _ hq hF).eqSymm)
  exact coeff_scale_residue _ _ _ _ _ hq e

private def derivativePrefix (g g' : PTm 2) (p k F B B' m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
      (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
      (inst2 g (var 0) (Syn.shift B)) ≐ inst2 g' (var 0) (Syn.shift B'))

omit [Coefficients] [ModularCoefficients] in
ipra_subst derivativePrefix [subst_coeffScale,subst_inst2,subst_weight,pw,Syn.subst_shift,Syn.shift_subst]

omit [ModularCoefficients] in
private theorem derivative_prefix_at {g g' : PTm 2} {p k F B B' m i : PTm n}
    (h : Γ ⊢[PRAAx] derivativePrefix g g' p k F B B' m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (weight p k (i+i) i) (inst2 g i B) ≐ inst2 g' i B' := by
  ipra_elim h at i with [hi] using [derivativePrefix,subst_coeffScale,subst_inst2,subst_weight,pw]

theorem derivative_convolution (f g f' g' : PTm 2) (p k F R S A B A' B' m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
        (inst2 f (var 0) (Syn.shift A)) ≐ inst2 f' (var 0) (Syn.shift A')))
    (hb : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
        (inst2 g (var 0) (Syn.shift B)) ≐ inst2 g' (var 0) (Syn.shift B'))) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (m+m) m) (binomialConvolution f g q F R S A B m) ≐
      cauchy f' g' q F R S A' B' m := by
  dsimp only
  change Γ ⊢[PRAAx] derivativePrefix g g' p k F B B' m at hb
  refine fold_scale _ _ _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) ?_
  ipra_enter [hi] with [hp,hF,hb] using [subst_crossData,subst_derivativePrefix,subst_weight,subst_prime,pw]
  ipra_scope i sh Δ shifting [m]
  refine (scalar_right_congr _ _ _ (binomial_cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm
  have hle := Common.le_of_lt_succ hi
  refine (derivative_pair _ _ _ _ _ _ _ _ _ hp hF hle).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (ha.allOpen.wk.impE hle)
    (derivative_prefix_at hb (Common.monus_le_self m' i))

#print axioms derivative_pair
#print axioms derivative_convolution

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
