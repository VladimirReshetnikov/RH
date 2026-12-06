import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorBezout
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality

/-! # The tested monic quotient computes the power-factor certificate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient

open_ipra
open GaussianCoefficientL1 (sub_lookup)
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open GaussianPowerFactorBezout (bezout_of_euler_product eulerIdentity leftWitness rightWitness)
open GaussianRationalDerivativeBuffers (derivative_ext pad_derivative)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_equal subst_gridEqual)
open GaussianRationalHorner (evaluate hornerF horner_canonical qmul canonical_congr subst_evaluate)
open GaussianRationalLinearProduct (horner_ext)
open GaussianRationalMonicReduction
  (reducedQuotient reducedRemainder subst_reducedQuotient subst_reducedRemainder reduction_evaluation)
open GaussianRationalNaturalScale (natScale_congr)
open GaussianRationalPolynomialBuffers
  (leftPad pad_evaluation pad_length zeros zeros_evaluation subst_leftPad subst_zeros)
open GaussianRationalPolynomialProduct (product product_length product_canonical product_evaluation subst_product)
open GaussianRationalSyntheticDivision
  (qone qadd_congr qmul_congr subst_qone canonicalCoefficients subst_canonicalCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length
local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

def cofactor (F m k : PTm n) : PTm n := reducedQuotient F (binomial (succ k)) m (succ k)
def zeroRemainder (F m k : PTm n) : Fm PTm n := reducedRemainder F (binomial (succ k)) m (succ k) ≐ zeros m

ipra_subst cofactor [GaussianRationalPowerMinusOne.subst_polynomial]
ipra_subst zeroRemainder [GaussianRationalPowerMinusOne.subst_polynomial]

theorem cofactor_length (F m k : PTm n) : Γ ⊢[PRAAx] length (cofactor F m k) ≐ succ (succ (succ k)) :=
  GaussianRationalMonicReduction.quotient_length _ _ _ _

theorem power_product_evaluation (F m k z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (zero : Γ ⊢[PRAAx] zeroRemainder F m k) :
    Γ ⊢[PRAAx] evaluate (product F (cofactor F m k) m (succ (succ k))) z ≐ evaluate (binomial (succ k)) z := by
  have rem := (GaussianRationalMonicReduction.evaluate_congr zero (.eqRefl z)).eqTrans (zeros_evaluation m z)
  have read := reduction_evaluation F (binomial (succ k)) m (succ k) z hm hF lead
    (GaussianRationalPowerMinusOne.polynomial_length (succ k))
  have e := read.eqTrans ((qadd_congr (.eqRefl _) rem).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)))
  exact (product_evaluation _ _ _ _ _ hF (cofactor_length F m k)).eqTrans e.eqSymm

private theorem binomial_canonical (N : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (binomial N) := by
  unfold canonicalCoefficients
  ipra_enter [hi] using [subst_length, GaussianRationalPowerMinusOne.subst_polynomial]
  let U := Syn.shift N
  have idx := lt_congr (.eqRefl _) (GaussianRationalPowerMinusOne.polynomial_length U) hi
  exact canonical_congr (sub_lookup (GaussianRationalPowerMinusOne.monomial U)
    (GaussianRationalPowerMinusOne.paddedOne U) (succ U) (var 0) idx)
    (GaussianRationalMetric.qsub_canonical _ _)

private def equalRows (B C L : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift L) ⟶ entry (Syn.shift B) (var 0) ≐ entry (Syn.shift C) (var 0))
ipra_subst equalRows [Syn.subst_shift, Syn.shift_subst, subst_entry]

private theorem exact_rows_of_grid (B C d : PTm n)
    (hB : Γ ⊢[PRAAx] length B ≐ succ d) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hCanB : Γ ⊢[PRAAx] canonicalCoefficients B) (hCanC : Γ ⊢[PRAAx] canonicalCoefficients C)
    (grid : Γ ⊢[PRAAx] gridEqual B C d) :
    Γ ⊢[PRAAx] equalRows B C (succ d) := by
  unfold equalRows
  ipra_enter [hi] with [hB, hC, hCanB, hCanC, grid] using [subst_length, subst_entry, subst_canonicalCoefficients, subst_gridEqual]
  exact coefficient_equal (Syn.shift B) (Syn.shift C) (Syn.shift d) (var 0) hB hC hCanB hCanC grid
    ((succ_monus_succ _ _).eqSymm.eqTrans hi)

private theorem euler_of_padded_binomial (B L k t : PTm n)
    (hB : Γ ⊢[PRAAx] length B ≐ L) (hC : Γ ⊢[PRAAx] length (leftPad (binomial (succ k)) t) ≐ L)
    (rows : Γ ⊢[PRAAx] equalRows B (leftPad (binomial (succ k)) t) L) :
    Γ ⊢[PRAAx] eulerIdentity B (succ k) := by
  unfold eulerIdentity
  ipra_enter with [hB, hC, rows] using [subst_length, subst_equalRows, subst_leftPad, GaussianRationalPowerMinusOne.subst_polynomial]
  let z : PTm (n+1) := var 0
  let U := Syn.shift B
  let V := binomial (succ (Syn.shift k))
  let P := leftPad V (Syn.shift t)
  let J := Syn.shift L
  have diff := (derivative_ext U P z J hB hC rows).eqTrans (pad_derivative V (Syn.shift t) z)
  have eval := (congrAp3 hornerF hB (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_ext U P z J J rows (le_refl _)).eqTrans
      ((congrAp3 hornerF hC.eqSymm (.eqRefl _) (.eqRefl _)).eqTrans (pad_evaluation V (Syn.shift t) z)))
  exact (qmul_congr (.eqRefl _) diff).eqTrans
    ((GaussianRationalPowerMinusOne.polynomial_euler _ z).eqTrans
      (natScale_congr (.eqRefl _) (qadd_congr eval.eqSymm (.eqRefl _))))

/-- When actual monic reduction has zero remainder, the computed (possibly
padded) quotient gives the Euler identity at exactly the original order. -/
theorem cofactor_euler (F m k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry F zero ≐ qone) (hZero : Γ ⊢[PRAAx] zeroRemainder F m k) :
    Γ ⊢[PRAAx] eulerIdentity (product F (cofactor F m k) m (succ (succ k))) (succ k) := by
  let Q := cofactor F m k
  let M := succ (succ k)
  let d := m+M
  let B := product F Q m M
  let C := leftPad (binomial (succ k)) (succ m)
  have hB : Γ ⊢[PRAAx] length B ≐ succ d := product_length F Q m M
  have hC : Γ ⊢[PRAAx] length C ≐ succ d :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) (GaussianRationalPowerMinusOne.polynomial_length _)).eqTrans (by unfold d M; ipra_ring))
  have hCanB := product_canonical (Γ := Γ) F Q m M
  have hCanC : Γ ⊢[PRAAx] canonicalCoefficients C :=
    GaussianPolynomialMonicCompanion.pad_canonical _ _ (binomial_canonical (succ k))
  have grid : Γ ⊢[PRAAx] gridEqual B C d := by
    unfold gridEqual
    ipra_enter [hi] with [hm, hF, lead, hZero]
      using [B, C, Q, M, d, subst_length, subst_entry, subst_qone, subst_zeroRemainder, subst_product, subst_cofactor,
        subst_leftPad, GaussianRationalPowerMinusOne.subst_polynomial]
    let sh := fun u : PTm n => Syn.shift u
    let z := gridPoint (var 0 : PTm (n+1))
    exact (power_product_evaluation (sh F) (sh m) (sh k) z hm hF lead hZero).eqTrans
      (pad_evaluation (binomial (succ (sh k))) (succ (sh m)) z).eqSymm
  exact euler_of_padded_binomial B (succ d) k (succ m) hB hC
    (exact_rows_of_grid B C d hB hC hCanB hCanC grid)

theorem bezout_of_zero_remainder (F m k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry F zero ≐ qone) (hZero : Γ ⊢[PRAAx] zeroRemainder F m k) :
    Γ ⊢[PRAAx] bezoutIdentity F (leftWitness (cofactor F m k) (succ (succ k)) k) (rightWitness (cofactor F m k) k) :=
  bezout_of_euler_product F (cofactor F m k) m (succ (succ k)) k hF (cofactor_length F m k)
    (cofactor_euler F m k hm hF lead hZero)

end LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient
