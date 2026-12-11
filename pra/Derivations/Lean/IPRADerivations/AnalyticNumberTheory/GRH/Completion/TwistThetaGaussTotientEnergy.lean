import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCardinality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussParseval
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterNorm

/-! The finite native Fourier energy approaches the modulus times its
totient, including the exact support of the original twist coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussTotientEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (column columnBody)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_represents)
open ComplexLogarithmRemainder (oneCode normSq_scale normSq_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left)
open GeneratedExponentTables (count subst_count)
open MetricTactics (distance_refl)
open QSumTactics (qsum_distance_bounded)
open RetainedCharacterCardinality (principal_column_totient)
open RetainedCharacterColumnReindex (augmentedSample augmented_sample_principal subst_augmentedSample)
open TwistThetaGaussPairEnergy (energySum coefficientPair payload subst_payload)
open TwistThetaGaussParseval (finite_parseval referenceEnergy referenceBody reference_at pairBudget)
open TwistThetaNativeCharacterNorm (native_nonunit native_unit_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitMask (H a : PTm n) : PTm n :=
  StandardGaussianFiniteFolds.naturalPoint (eqb (gcd a H) one)

def unitBody : PTm 2 := unitMask (var 1) (var 0)

theorem unit_at (H a : PTm n) : inst2 unitBody a H = unitMask H a := by
  simp only [unitBody, unitMask, inst2, NonprincipalExponentCoefficient.subst_naturalPoint, subst_eqb,
    subst_gcd', Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, one, PTm.subst_succ, PTm.subst_zero]

theorem unit_mask_unit (H a : PTm n) (hu : Γ ⊢[PRAAx] gcd a H ≐ one) :
    Γ ⊢[PRAAx] unitMask H a ≐ qone := by
  change Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (eqb (gcd a H) one) ≐
    StandardGaussianFiniteFolds.naturalPoint one
  ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1)
    with [eqb_of_eq hu] using [NonprincipalExponentCoefficient.subst_naturalPoint]

theorem unit_mask_nonunit (H a : PTm n) (hu : Γ ⊢[PRAAx] neg (gcd a H ≐ one)) :
    Γ ⊢[PRAAx] unitMask H a ≐ qzero := by
  change Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (eqb (gcd a H) one) ≐
    StandardGaussianFiniteFolds.naturalPoint zero
  ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1)
    with [eqb_of_ne hu] using [NonprincipalExponentCoefficient.subst_naturalPoint]

private theorem coefficient_norm (q o d c a s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (coefficientPair q o d c a a) (unitMask (q*d) a) productBudget (unit s) := by
  refine .orE (eq_or_ne (gcd a (q*d)) one) ?_ ?_
  · ipra_branch hu with [hq, hd, ho, hc]
    exact distance_congr (.eqRefl _) (unit_mask_unit (q*d) a hu).eqSymm (.eqRefl _) (.eqRefl _)
      (native_unit_square q o d c a s hq hd ho hu hc)
  · ipra_branch hu with [hq, hd, ho]
    have z := native_nonunit q o d c a (Common.pos_of_two_le hq) hd ho hu
    have zero : neg (gcd a (q*d) ≐ one) :: Γ ⊢[PRAAx] coefficientPair q o d c a a ≐ qzero :=
      (qmul_congr z (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact distance_congr zero.eqSymm (unit_mask_nonunit (q*d) a hu).eqSymm (.eqRefl _) (.eqRefl _) (distance_refl (unit_positive s))

private def principalMatrix : PTm 3 := augmentedSample (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

private theorem principal_at (H p a : PTm n) :
    Γ ⊢[PRAAx] inst3 principalMatrix a (count H) (pairT H p) ≐ unitMask H a := by
  simp only [principalMatrix, inst3, subst_augmentedSample, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine (?_ : Γ ⊢[PRAAx] _ ≐ augmentedSample H p a (count H)).eqTrans (augmented_sample_principal H p a)
  ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair H p, snd_pair H p, .eqRefl a, .eqRefl (count H)] using [subst_augmentedSample]

private theorem unit_mass (H p : PTm n) :
    Γ ⊢[PRAAx] sum unitBody H H ≐ StandardGaussianFiniteFolds.naturalPoint (phi H) := by
  refine (?_ : Γ ⊢[PRAAx] sum unitBody H H ≐ column principalMatrix (count H) H (pairT H p)).eqTrans
    (principal_column_totient H p)
  ipra_qsum_congr [_live] using [column, subst_count, shift_pairT]
  rw [unit_at]
  exact (principal_at (Syn.shift H) (Syn.shift p) (var 0)).eqSymm

/-- Repeating a literal Gaussian value on precisely the units multiplies
it by the exact totient of the full interval. -/
theorem weighted_unit_mass (H p z : PTm n) :
    Γ ⊢[PRAAx] sum (multiplyBody unitBody) H (pairT z H) ≐
      qmul z (StandardGaussianFiniteFolds.naturalPoint (phi H)) :=
  (sum_multiply unitBody z H H).eqTrans (qmul_congr (.eqRefl _) (unit_mass H p))

def totientEnergy (q d : PTm n) : PTm n :=
  qmul (naturalPoint (q*d)) (StandardGaussianFiniteFolds.naturalPoint (phi (q*d)))

private theorem natural_bound (H : PTm n) : Γ ⊢[PRAAx] bounded (naturalPoint H) H one :=
  bounded_of_same_denominator (le_refl one) (natural_point_represents H)
    (le_congr (((normSq_scale H oneCode).eqTrans (congrMul (.eqRefl _) normSq_one)).eqTrans
      (by ipra_ring)).eqSymm (.eqRefl _) (le_refl (H*H)))

private theorem weighted_unit_at (q o d c p a s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hO : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let H := q*d
    Γ ⊢[PRAAx] distanceBounded (inst2 referenceBody a (pairT H (payload q o d c p)))
      (inst2 (multiplyBody unitBody) a (pairT (naturalPoint H) H)) (H*productBudget) (unit s) := by
  intro H
  have left := (reference_at (Γ := Γ) q o d c p a).eqTrans
    (qmul_commutative _ (naturalPoint H))
  have right := multiply_body_at (Γ := Γ) unitBody (naturalPoint H) a H
  rw [unit_at] at right
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive s) (natural_bound H)
      (coefficient_norm q o d c a s hq hd hO hc))

/-- The diagonal reference in Parseval has its actual totient mass,
up to the original retained root precision. -/
theorem reference_totient (q o d c p s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let H := q*d
    Γ ⊢[PRAAx] distanceBounded (referenceEnergy q o d c p) (totientEnergy q d)
      (H*(H*productBudget)) (unit s) := by
  intro H
  have rows := qsum_distance_bounded referenceBody (multiplyBody unitBody) H
    (pairT H (payload q o d c p)) (pairT (naturalPoint H) H) (H*productBudget) (unit s) (unit_positive s) (by
      ipra_enter [_live] with [hq, hd, ho, hc] using [H, subst_payload, subst_naturalPoint, subst_pairT,
        PTm.subst_mul, phasePrecisionFloor, productBudget, unit, pw, subst_ap2]
      let sh (r : PTm n) := Syn.shift r
      exact weighted_unit_at (sh q) (sh o) (sh d) (sh c) (sh p) (var 0) (sh s) hq hd ho hc)
  exact distance_congr (.eqRefl _) (weighted_unit_mass H p (naturalPoint H)) (.eqRefl _) (.eqRefl _) rows

/-- The actual finite Fourier energy is close to `P * φ(P)`,
with separate budgets for its phase and character clocks. -/
theorem frequency_totient (q o d c p s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hs : Γ ⊢[PRAAx] le (separationPrecision (q*d)) s)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let H := q*d
    Γ ⊢[PRAAx] distanceBounded (energySum q o d c p) (totientEnergy q d)
      ((H*H)*pairBudget H (pw (num 3) (num 8))+H*(H*productBudget)) (unit s) := by
  intro H
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_mul q d
    (le_trans (le_succ_self one) hq) (Common.one_le_of_pos hd)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s)
    (finite_parseval q o d c p s (Common.pos_of_two_le hq) ho hH hs hp)
    (reference_totient q o d c p s hq hd ho hc)

#print axioms frequency_totient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussTotientEnergy
