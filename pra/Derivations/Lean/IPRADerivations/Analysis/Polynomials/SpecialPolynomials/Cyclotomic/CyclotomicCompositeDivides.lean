import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBinomialValue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicCompositeValues
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicGeometricPolynomial

/-!
# Moving one more factor into a divisor of `X^(k+1) − 1`

Notation as in `CyclotomicCompositeValues`: for rational coefficient lists `S`, `P` with leading
coefficient one, `monicOf S` is the monic Gaussian list of `S`, `degreeOf S = length S − 1`, and
`productOf S P` the rational product list. For a term `k`:

* `dividesBinomial S k`: `deg S ≥ 1` and the monic division of `X^(k+1) − 1` by `S` leaves
  remainder zero (`zeroRemainder (monicOf S) (degreeOf S) k`), i.e. `S ∣ X^(k+1) − 1`;
* `phiDivides S P k`: the monic division of the computed cofactor `(X^(k+1) − 1)/S`
  (`GaussianPowerFactorMonicQuotient.cofactor`) by `P` leaves remainder zero, i.e.
  `P ∣ (X^(k+1) − 1)/S`;
* `quotientOf S P k`: the computed quotient `((X^(k+1) − 1)/S)/P`.

Proved, for arbitrary terms:

* `divisor_point`: from `dividesBinomial S k` and `phiDivides S P k`,
  `X^(k+1) − 1 = (S·P)·((X^(k+1) − 1)/S)/P` at every point (`S`, `P` with leading one, `deg P ≥ 1`);
* `next_divides`: **hence `dividesBinomial (S·P) k`** (`CyclotomicExactRemainder.zero_remainder_of_factor`);
* `first_point`, `first_divides`: if `S` is the constant list one and `P` is the computed `Φ_1`,
  then `X^(k+1) − 1 = (S·P)·(1 + X + … + X^k)`, hence `dividesBinomial (S·P) k` with no further
  hypothesis;
* `lead_congr`, `divides_congr`: transport along equal lists.

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeDivides

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul qadd evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qone_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder reduction_evaluation evaluate_congr
  singleton singleton_length singleton_lookup singleton_evaluation)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length zeroRemainder power_product_evaluation)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed scalarOne)
open RationalPolynomialBuffersGaussianEmbedding (embeddedEntries)
open CyclotomicRowsConstantBridge (monicList monic_list_length monic_list_lead)
open CyclotomicProgramDivisorProduct (divisorStage divisorStep stage_zero stage_succ)
open CyclotomicProgramTable (table cyclotomicList)
open CyclotomicExactDivides (divisorDegree zero_case_value)
open CyclotomicExactRemainder (zero_remainder_of_factor)
open CyclotomicBinomialValue (binomial_value linear_value)
open CyclotomicCompositeValues (degreeOf monicOf productOf monic_value product_value product_degree)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "geometric" => GaussianCyclicGeometricPolynomial.coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Definitions -/

/-- `S ∣ X^(k+1) − 1`, with `deg S ≥ 1`. -/
def dividesBinomial (S k : PTm n) : Fm PTm n :=
  le one (degreeOf S) ⋏ zeroRemainder (monicOf S) (degreeOf S) k

/-- `P ∣ (X^(k+1) − 1)/S`: the division of the computed cofactor by `P` is exact. -/
def phiDivides (S P k : PTm n) : Fm PTm n :=
  reducedRemainder (monicOf P) (cofactor (monicOf S) (degreeOf S) k) (degreeOf P) (succ (succ k)) ≐
    GaussianRationalPolynomialBuffers.zeros (degreeOf P)

/-- The computed quotient `((X^(k+1) − 1)/S)/P`. -/
def quotientOf (S P k : PTm n) : PTm n :=
  reducedQuotient (monicOf P) (cofactor (monicOf S) (degreeOf S) k) (degreeOf P) (succ (succ k))

ipra_subst dividesBinomial
ipra_subst phiDivides
ipra_subst quotientOf

/-! ### Transport -/

theorem lead_congr {S S' : PTm n} (h : Γ ⊢[PRAAx] S ≐ S') (hS : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone) :
    Γ ⊢[PRAAx] embed (entry S' zero) ≐ qone :=
  (RationalGaussianEmbedding.embed_congr (entry_congr h.eqSymm (.eqRefl _))).eqTrans hS

theorem divides_congr {S S' k : PTm n} (h : Γ ⊢[PRAAx] S ≐ S') (hS : Γ ⊢[PRAAx] dividesBinomial S k) :
    Γ ⊢[PRAAx] dividesBinomial S' k := by
  ipra_eqSubst (dividesBinomial (var 0) (Syn.shift k)) using h, hS

theorem monic_congr {S S' : PTm n} (h : Γ ⊢[PRAAx] S ≐ S') : Γ ⊢[PRAAx] monicOf S ≐ monicOf S' := by
  ipra_congr (monicOf (var 0) : PTm 1) with [h]

/-! ### The general step -/

/-- **The factorization after moving `P` into the divisor.** -/
theorem divisor_point (S P k z : PTm n) (hS : Γ ⊢[PRAAx] length S ≐ succ (pred (length S)))
    (hP : Γ ⊢[PRAAx] length P ≐ succ (pred (length P)))
    (leadS : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone) (leadP : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone)
    (hDS : Γ ⊢[PRAAx] dividesBinomial S k) (he : Γ ⊢[PRAAx] le one (degreeOf P))
    (hR : Γ ⊢[PRAAx] phiDivides S P k) :
    Γ ⊢[PRAAx] evaluate (binomial (succ k)) z ≐
      qmul (evaluate (monicOf (productOf S P)) z) (evaluate (quotientOf S P k) z) := by
  let F := monicOf S
  let D := degreeOf S
  let Φ := monicOf P
  let e := degreeOf P
  let Cof := cofactor F D k
  have hD : Γ ⊢[PRAAx] le one D := hDS.andE₁
  have hZ : Γ ⊢[PRAAx] zeroRemainder F D k := hDS.andE₂
  have p1 := power_product_evaluation F D k z hD (monic_list_length _ _) (monic_list_lead _ _) hZ
  have p2 := GaussianRationalPolynomialProduct.product_evaluation (Γ := Γ) F Cof D (succ (succ k)) z
    (monic_list_length _ _) (cofactor_length F D k)
  have r := reduction_evaluation (Γ := Γ) Φ Cof e (succ (succ k)) z he (monic_list_length _ _)
    (monic_list_lead _ _) (cofactor_length F D k)
  have r0 : Γ ⊢[PRAAx] evaluate (reducedRemainder Φ Cof e (succ (succ k))) z ≐ qzero :=
    (evaluate_congr hR (.eqRefl z)).eqTrans (GaussianRationalPolynomialBuffers.zeros_evaluation e z)
  ipra_gauss_eq with [p1, p2, r, r0, product_value S P z hS hP leadS leadP] using [quotientOf]

theorem product_degree_positive (S P : PTm n) (he : Γ ⊢[PRAAx] le one (degreeOf P)) :
    Γ ⊢[PRAAx] le one (degreeOf (productOf S P)) :=
  le_congr (.eqRefl _) (product_degree S P).eqSymm (le_trans he (le_add_left _ _))

/-- **Moving `P` into the divisor.** If `S ∣ X^(k+1) − 1` and `P ∣ (X^(k+1) − 1)/S`, then
`S·P ∣ X^(k+1) − 1`. -/
theorem next_divides (S P k : PTm n) (hS : Γ ⊢[PRAAx] length S ≐ succ (pred (length S)))
    (hP : Γ ⊢[PRAAx] length P ≐ succ (pred (length P)))
    (leadS : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone) (leadP : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone)
    (hDS : Γ ⊢[PRAAx] dividesBinomial S k) (he : Γ ⊢[PRAAx] le one (degreeOf P))
    (hR : Γ ⊢[PRAAx] phiDivides S P k) : Γ ⊢[PRAAx] dividesBinomial (productOf S P) k := by
  have hdeg := product_degree_positive S P he
  refine .andI hdeg ?_
  refine zero_remainder_of_factor (monicOf (productOf S P)) (quotientOf S P k) (degreeOf (productOf S P))
    (succ (succ (succ k))) k hdeg (monic_list_length _ _) (monic_list_lead _ _)
    (GaussianRationalMonicReduction.quotient_length _ _ _ _) ?_
  ipra_enter with [hS, hP, leadS, leadP, hDS, he, hR]
  exact divisor_point _ _ _ (var 0) hS hP leadS leadP hDS he hR

/-! ### The first step: `Φ_1 = X − 1` -/

theorem unit_embedded (S : PTm n) (hS1 : Γ ⊢[PRAAx] length S ≐ one)
    (lead : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone) :
    Γ ⊢[PRAAx] embeddedEntries S (singleton qone) (length S) := by
  unfold embeddedEntries
  ipra_enter [hi] with [hS1, lead]
  have i0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) hS1 hi)) (zero_le _)
  exact (RationalGaussianEmbedding.embed_congr (entry_congr (.eqRefl _) i0)).eqTrans
    (lead.eqTrans ((singleton_lookup _).eqSymm.eqTrans (entry_congr (.eqRefl _) i0.eqSymm)))

theorem rem_one (m : PTm n) : Γ ⊢[PRAAx] rem m (succ zero) ≐ zero :=
  (div_mod_unique_at (Common.pos_of_one_le (Common.one_le_succ zero))
    (by ipra_ring : Γ ⊢[PRAAx] m ≐ succ zero * m + zero) (Common.one_le_succ zero)).andE₂

theorem step_keep (T m e A : PTm n) (he : Γ ⊢[PRAAx] Signum.sg e ≐ one)
    (hr : Γ ⊢[PRAAx] Signum.sg (rem m e) ≐ one) : Γ ⊢[PRAAx] divisorStep T m e A ≐ A :=
  (RationalArithmetic.select_one _ _ _ he).eqTrans (RationalArithmetic.select_one _ _ _ hr)

theorem stage_one (T m : PTm n) : Γ ⊢[PRAAx] divisorStage T m (succ zero) ≐ singleton scalarOne :=
  (stage_succ T m zero).eqTrans ((RationalArithmetic.select_zero _ _ _ Signum.sg_zero).eqTrans
    (stage_zero T m))

theorem divisor_degree_one : Γ ⊢[PRAAx] divisorDegree (zero : PTm n) ≐ zero :=
  (congrPred ((congrFst (stage_one (table zero) (succ zero))).eqTrans
    (singleton_length _))).eqTrans (pred_succ zero)

/-- **The factorization at the first divisor.** -/
theorem first_point (S P k z : PTm n) (hS1 : Γ ⊢[PRAAx] length S ≐ one)
    (leadS : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone)
    (hP : Γ ⊢[PRAAx] length P ≐ succ (pred (length P))) (leadP : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone)
    (hP1 : Γ ⊢[PRAAx] P ≐ cyclotomicList (succ zero)) :
    Γ ⊢[PRAAx] evaluate (binomial (succ k)) z ≐
      qmul (evaluate (monicOf (productOf S P)) z) (evaluate (geometric (succ k)) z) := by
  have hS : Γ ⊢[PRAAx] length S ≐ succ (pred (length S)) :=
    hS1.eqTrans (congrSucc ((congrPred hS1).eqTrans (pred_succ _)).eqSymm)
  have vS : Γ ⊢[PRAAx] evaluate (monicOf S) z ≐ qone :=
    (monic_value S (singleton qone) z hS leadS ((singleton_length _).eqTrans hS1.eqSymm)
      (unit_embedded S hS1 leadS)).eqTrans ((singleton_evaluation qone z).eqTrans (recode_eq _ qone_canonical))
  have vP : Γ ⊢[PRAAx] evaluate (monicOf P) z ≐ qsub z qone :=
    (evaluate_congr (monic_congr hP1) (.eqRefl z)).eqTrans
      ((zero_case_value zero z divisor_degree_one).eqTrans (linear_value z))
  ipra_gauss_eq with [vS, vP, product_value S P z hS hP leadS leadP, binomial_value (succ k) z,
    GaussianCyclicGeometricPolynomial.geometric_factorization (succ k) z]

/-- **The first divisor.** The constant list one times the computed `Φ_1` divides `X^(k+1) − 1`. -/
theorem first_divides (S P k : PTm n) (hS1 : Γ ⊢[PRAAx] length S ≐ one)
    (leadS : Γ ⊢[PRAAx] embed (entry S zero) ≐ qone)
    (hP : Γ ⊢[PRAAx] length P ≐ succ (pred (length P))) (leadP : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone)
    (hP1 : Γ ⊢[PRAAx] P ≐ cyclotomicList (succ zero)) (he : Γ ⊢[PRAAx] le one (degreeOf P)) :
    Γ ⊢[PRAAx] dividesBinomial (productOf S P) k := by
  have hdeg := product_degree_positive S P he
  refine .andI hdeg ?_
  refine zero_remainder_of_factor (monicOf (productOf S P)) (geometric (succ k)) (degreeOf (productOf S P))
    k k hdeg (monic_list_length _ _) (monic_list_lead _ _)
    (GaussianCyclicGeometricPolynomial.coefficients_length _) ?_
  ipra_enter with [hS1, leadS, hP, leadP, hP1]
  exact first_point _ _ _ (var 0) hS1 leadS hP leadP hP1

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeDivides
