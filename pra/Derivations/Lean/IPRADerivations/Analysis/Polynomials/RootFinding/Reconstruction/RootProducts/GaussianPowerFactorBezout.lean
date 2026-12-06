import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalPowerMinusOne
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDerivative
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianExactMonicSampleSeparation
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductPascal

/-! # An explicit Bézout certificate for each factor of X^N - 1 -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPowerFactorBezout

open_ipra
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open GaussianGammaHarmonicIncrement (reciprocalPoint)
open GaussianRationalHorner (evaluate horner_canonical qadd qmul qadd_canonical)
open GaussianRationalHornerDerivative (prefixF)
open GaussianRationalNaturalScale (natScale natScale_as_product subst_natScale)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_evaluation)
open GaussianRationalPolynomialBuffers (appendZero append_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity qmul_add)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPolynomialProduct (product product_evaluation)
open GaussianRationalPolynomialProductDerivative (product_derivative)
open GaussianCoefficientL1 (subCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length
local notation "derivative" => GaussianRationalHornerDerivative.evaluate
local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

/-- The first witness is `X H'/N - H` for a cofactor `H` and `N = k+1`. -/
def leftWitness (H M k : PTm n) : PTm n :=
  subCoefficients (scaled (eulerCoefficients H M) (reciprocalPoint k)) H (succ M)

/-- The second witness is `X H/N` at the same order. -/
def rightWitness (H k : PTm n) : PTm n := scaled (appendZero H) (reciprocalPoint k)

ipra_subst leftWitness
ipra_subst rightWitness

theorem left_witness_evaluation (H M k z : PTm n) (hH : Γ ⊢[PRAAx] length H ≐ succ M) :
    Γ ⊢[PRAAx] evaluate (leftWitness H M k) z ≐
      qsub (qmul (reciprocalPoint k) (qmul z (derivative H z))) (evaluate H z) := by
  let C := eulerCoefficients H M
  let S := scaled C (reciprocalPoint k)
  exact (GaussianRationalMonicCompanion.difference_evaluation S H (succ M) z
    ((scaled_length C _).eqTrans (euler_length H M)) hH).eqTrans
      (qsub_congr ((evaluation_linearity C _ z).eqTrans
        (qmul_congr (.eqRefl _) (euler_evaluation H M z hH))) (.eqRefl _))

theorem right_witness_evaluation (H k z : PTm n) :
    Γ ⊢[PRAAx] evaluate (rightWitness H k) z ≐
      qmul (reciprocalPoint k) (qmul (evaluate H z) z) :=
  (evaluation_linearity (appendZero H) (reciprocalPoint k) z).eqTrans
    (qmul_congr (.eqRefl _) (append_evaluation H z))

private theorem commute_at_start (a b c : PTm n) : Γ ⊢[PRAAx]
    qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative a b c).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative a b) (.eqRefl _)).eqTrans (qmul_associative b a c))

private theorem combine_witnesses (r z h dh f df : PTm n) : Γ ⊢[PRAAx]
    qadd (qmul (qsub (qmul r (qmul z dh)) h) f) (qmul (qmul r (qmul h z)) df) ≐
      qsub (qmul r (qmul z (qadd (qmul df h) (qmul f dh)))) (qmul f h) := by
  have first : Γ ⊢[PRAAx] qmul (qsub (qmul r (qmul z dh)) h) f ≐
      qsub (qmul r (qmul z (qmul f dh))) (qmul f h) :=
    (qmul_commutative _ _).eqTrans ((GaussianRationalRoundedPower.multiplication_difference _ _ _).eqSymm.eqTrans
      (qsub_congr ((commute_at_start f r (qmul z dh)).eqTrans
        (qmul_congr (.eqRefl _) (commute_at_start f z dh))) (.eqRefl _)))
  have second : Γ ⊢[PRAAx] qmul (qmul r (qmul h z)) df ≐ qmul r (qmul z (qmul df h)) :=
    (qmul_commutative _ _).eqTrans ((commute_at_start df r (qmul h z)).eqTrans
      (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (qmul_commutative h z)).eqTrans (commute_at_start df z h))))
  refine (qadd_congr first second).eqTrans ?_
  unfold qsub
  exact (GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
    ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqSymm.eqTrans
      (qadd_congr ((qmul_add _ _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) (qmul_add _ _ _).eqSymm)) (.eqRefl _)))

private theorem derivative_congr {A B z : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] derivative A z ≐ derivative B z :=
  congrAp3 prefixF (congrFst h) h (.eqRefl _)

/-- The Euler identity of a normalized power-factor product. -/
def eulerIdentity (B N : PTm n) : Fm PTm n := .all
  (qmul (var 0) (derivative (Syn.shift B) (var 0)) ≐
    natScale (Syn.shift N) (qadd (evaluate (Syn.shift B) (var 0)) qone))

ipra_subst eulerIdentity [Syn.subst_shift, Syn.shift_subst, GaussianRationalHornerDerivative.subst_evaluate]

private theorem euler_identity_at (B N z : PTm n) (h : Γ ⊢[PRAAx] eulerIdentity B N) :
    Γ ⊢[PRAAx] qmul z (derivative B z) ≐ natScale N (qadd (evaluate B z) qone) := by
  simpa only [eulerIdentity, Fm.subst_eq, GaussianRationalHorner.subst_qmul,
    GaussianRationalHorner.subst_qadd, GaussianRationalHorner.subst_evaluate,
    GaussianRationalHornerDerivative.subst_evaluate, GaussianRationalSyntheticDivision.subst_qone, subst_natScale,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h.allE z

theorem bezout_of_euler_product (F H m M k : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m) (hH : Γ ⊢[PRAAx] length H ≐ succ M)
    (hEuler : Γ ⊢[PRAAx] eulerIdentity (product F H m M) (succ k)) :
    Γ ⊢[PRAAx] bezoutIdentity F (leftWitness H M k) (rightWitness H k) := by
  unfold bezoutIdentity
  ipra_enter with [hF, hH, hEuler]
    using [Foundations.SequenceComposition.subst_length, subst_eulerIdentity, GaussianRationalPolynomialProduct.subst_product]
  let sh := fun t : PTm n => Syn.shift t
  let z : PTm (n+1) := var 0
  let C := product (sh F) (sh H) (sh m) (sh M)
  let c := evaluate C z
  let d := derivative C z
  let r := reciprocalPoint (sh k)
  let f := evaluate (sh F) z
  let h := evaluate (sh H) z
  let df := derivative (sh F) z
  let dh := derivative (sh H) z
  have eval : Γ.map Fm.shift ⊢[PRAAx] qmul f h ≐ c :=
    (product_evaluation _ _ _ _ _ hF hH).eqSymm
  have deriv : Γ.map Fm.shift ⊢[PRAAx] qadd (qmul df h) (qmul f dh) ≐ d :=
    (product_derivative _ _ _ _ _ hF hH).eqSymm
  have eulerAt := euler_identity_at C (succ (sh k)) z hEuler
  have one : Γ.map Fm.shift ⊢[PRAAx] qmul r (qmul z d) ≐ qadd c qone :=
    (qmul_congr (.eqRefl _) eulerAt).eqTrans
      ((qmul_congr (.eqRefl _) (natScale_as_product _ _)).eqTrans
        ((qmul_associative _ _ _).eqSymm.eqTrans
          ((qmul_congr ((qmul_commutative _ _).eqTrans (GaussianEulerBetaProductPascal.natural_reciprocal_unit _))
            (.eqRefl _)).eqTrans (GaussianEulerBetaProductPascal.one_left _ (qadd_canonical _ _)))))
  have same : Γ.map Fm.shift ⊢[PRAAx]
      qadd (qmul (evaluate (leftWitness (sh H) (sh M) (sh k)) z) f)
        (qmul (evaluate (rightWitness (sh H) (sh k)) z) df) ≐ qone :=
    (qadd_congr (qmul_congr (left_witness_evaluation _ _ _ _ hH) (.eqRefl _))
      (qmul_congr (right_witness_evaluation _ _ _) (.eqRefl _))).eqTrans
      ((combine_witnesses r z h dh f df).eqTrans
        ((qsub_congr ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) deriv)).eqTrans one) eval).eqTrans
          (qadd_sub_cancel _ _ GaussianRationalSyntheticDivision.qone_canonical)))
  exact same

/-- The polynomial division witness alone supplies the exact Bézout
identity of the original factor and its original Horner derivative. -/
theorem bezout_of_power_factor (F H m M k : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m) (hH : Γ ⊢[PRAAx] length H ≐ succ M)
    (factorization : Γ ⊢[PRAAx] product F H m M ≐ binomial (succ k)) :
    Γ ⊢[PRAAx] bezoutIdentity F (leftWitness H M k) (rightWitness H k) := by
  apply bezout_of_euler_product F H m M k hF hH
  unfold eulerIdentity
  ipra_enter with [factorization]
    using [GaussianRationalPolynomialProduct.subst_product, GaussianRationalPowerMinusOne.subst_polynomial]
  let z : PTm (n+1) := var 0
  have ev := GaussianRationalMonicReduction.evaluate_congr factorization (.eqRefl z)
  exact (qmul_congr (.eqRefl _) (derivative_congr factorization)).eqTrans
    ((GaussianRationalPowerMinusOne.polynomial_euler _ z).eqTrans
      (GaussianRationalNaturalScale.natScale_congr (.eqRefl _) (qadd_congr ev.eqSymm (.eqRefl _))))

end LeanProofs.IPRA.Analysis.GaussianPowerFactorBezout
