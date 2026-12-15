import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PowerWeights
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Valuation bounds under multiplication and clearing

A comparison k x = K y with integral y controls the numerator of x
at a prime. Divisibility after reduction is stable under multiplication
by integral factors and finite sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integral_multiply denominator_valuation_zero)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open RationalPrimeValuation (nonzero value_multiply value_of_representation subst_nonzero subst_value)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (val)
open ValuationMul (val_one val_congr)
open RationalPowerWeights (weight subst_weight scaled pays)
open RationalAlgebra (multiply_associative multiply_congr)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open RationalGaussianEmbedding (scalarZero)
open private value_zero_of_abs from IPRADerivations.Analysis.RationalArithmetic.Distances.Scalar.RationalSupMetric
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_multiple_value (p k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] nonzero (multiply (natCode k) x) ⋏
      ZT.eq (ν p (multiply (natCode k) x)) (ZT.ofNat (val p k) + ν p x) := by
  have h := value_of_representation p (natCode k) one (ZT.ofNat k) hp
    (le_congr (.eqRefl _) (zabs_ofNat k).eqSymm hk) (le_refl _)
    (GaussianRationalSyntheticBounds.natCode_represents k)
  have e : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat k)),val p one⟩ : ZT n) (ZT.ofNat (val p k)) :=
    (congrAdd (val_congr p (zabs_ofNat k)) (.eqRefl zero)).eqTrans
      (congrAdd (.eqRefl _) (val_one hp.andE₁).eqSymm)
  have a := value_multiply p (natCode k) x hp h.andE₁ hx
  refine .andI a.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq a.andE₂,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq h.andE₂,ZT.toZ_eq e]

#print axioms natural_multiple_value

theorem euler_valuation (p k K x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hK : Γ ⊢[PRAAx] le one K)
    (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] integral p y)
    (h : Γ ⊢[PRAAx] multiply (natCode k) x ≐ multiply (natCode K) y) :
    Γ ⊢[PRAAx] le (val p K + val p (denominatorOf x)) (val p k + val p (zabs (numeratorOf x))) := by
  have l := natural_multiple_value p k x hp hk hx
  ipra_rw [h] at l using [subst_nonzero,subst_value]
  have ny := (RationalPrimeFactors.factors _ _ l.andE₁).andE₂
  have r := natural_multiple_value p K y hp hK ny
  have eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (val p k) + ν p x) (ZT.ofNat (val p K) + ν p y) :=
    ZT.derive ((ZT.toZ_eq l.andE₂).symm.trans (ZT.toZ_eq r.andE₂))
  have d := denominator_valuation_zero p y hp hy
  change Γ ⊢[PRAAx] val p k + val p (zabs (numeratorOf x)) + (zero + val p (denominatorOf y)) ≐
    val p K + val p (zabs (numeratorOf y)) + (zero + val p (denominatorOf x)) at eq
  ipra_rw [d,zero_add,add_zero,zero_add] at eq
  exact le_congr (.eqRefl _) eq.eqSymm (add_le_add_right _ (le_add_right _ _))

#print axioms euler_valuation

def clears (p c y : PTm n) := integral p (multiply (RationalPowerWeights.weight p zero one c) y)
ipra_subst clears [RationalPowerWeights.subst_weight]

theorem clears_iff (p c y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (clears p c y)
      (nonzero y ⟶ le (c + val p (denominatorOf y)) (val p (zabs (numeratorOf y)))) := by
  have h := scaled p y zero one c hp
  refine .andI ?_ ?_
  · ipra_enter [ok,hy] with [h]
    have s := (h.iffMpr ok).impE hy
    change _ ⊢[PRAAx] le (zero + (val p (denominatorOf y) + (c*one + zero*zero)))
      (val p (zabs (numeratorOf y)) + (c*zero + zero*one) + zero) at s
    ipra_le sl s
  · ipra_enter [ok] with [h]
    apply h.iffMp
    unfold pays
    ipra_enter [hy] with [ok]
    have s := ok.impE hy
    change _ ⊢[PRAAx] le (zero + (val p (denominatorOf y) + (c*one + zero*zero)))
      (val p (zabs (numeratorOf y)) + (c*zero + zero*one) + zero)
    ipra_le sl s

theorem clears_product (p c x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] clears p c x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] clears p c (multiply x y) :=
  integral_congr _ (multiply_associative _ _ _).eqSymm (integral_multiply _ _ _ hp hx hy)

theorem clears_sum (f : PTm 2) (p c N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      clears (Syn.shift p) (Syn.shift c) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] clears p c (RationalFiniteSum.sum f N x) := by
  refine integral_congr _ (RationalSumLinearity.sum_homogeneous _ _ _ _).eqSymm
    (RationalDeterminantPrimeIntegral.integral_sum _ _ _ _ hp ?_)
  unfold RationalDeterminantPrimeIntegral.integralTerms
  ipra_enter [hi] using [subst_pairT,RationalPowerWeights.subst_weight]
  exact integral_congr _ (RationalSumLinearity.scaled_term _ _ _ _) (h.allOpen.wk.impE hi)

#print axioms clears_iff
#print axioms clears_product
#print axioms clears_sum

theorem nonzero_code (y : PTm n) (hf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed y)
    (hne : Γ ⊢[PRAAx] neg (y ≐ RationalGaussianEmbedding.scalarZero)) :
    Γ ⊢[PRAAx] nonzero y := by
  ipra_cases (zero_or_succ (zabs (numeratorOf y))) as [hz,hs] with [hf,hne]
  · refine .botE _ (hne.impE ?_)
    refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ hf
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (RationalRepresentations.represents_self y)
      (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one))
      (RationalNormalForm.denominator_positive y) (le_refl one) ?_
    apply ZT.derive
    simp only [ZT.toZ_mul,value_zero_of_abs _ hz,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  exact Order.zero_lt_of_eq_succ hs

theorem clears_congr {p c x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) (a : Γ ⊢[PRAAx] clears p c y) :
    Γ ⊢[PRAAx] clears p c x :=
  integral_congr p (RationalAlgebra.multiply_congr (.eqRefl _) h) a

theorem clears_zero (p c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] clears p c scalarZero :=
  integral_congr _ (RationalDivision.multiply_zero_right _)
    (RationalDeterminantPrimeIntegral.integral_normalize p one (ZT.ofNat zero) hp (le_refl one)
      (ValuationMul.not_dvd_one hp.andE₁))

#print axioms nonzero_code
#print axioms clears_congr
#print axioms clears_zero

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
