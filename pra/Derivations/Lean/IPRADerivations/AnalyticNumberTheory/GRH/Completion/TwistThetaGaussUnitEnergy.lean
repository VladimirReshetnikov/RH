import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussParseval
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterNorm

/-! A unit frequency has the original Gauss sum's squared norm up to an
explicit dyadic error. The comparison uses the literal rational samples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussUnitEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (product_distance)
open GaussianRationalConjugation (point point_bound point_distance point_mul subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count subst_count)
open QSumTactics (qsum_bounded)
open TwistThetaGaussFrequency (frequencyBody frequency_at frequencySum gauss_unit_frequency)
open TwistThetaGaussParseval (coefficientCap native_coefficient_cap)
open TwistThetaGaussPermutation (data body body_at)
open TwistThetaNativeCharacterNorm (native_unit_square)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleRadius : PTm n := pw (num 3) (num 8)
def transformRadius (H : PTm n) : PTm n := H*(sampleRadius*sampleRadius)
def multiplierBudget (H : PTm n) : PTm n := H*(sampleRadius*cyclicProductBudget)

def normProduct (z : PTm n) : PTm n := qmul z (point z)
ipra_subst normProduct

def gaussSum (q o d c p : PTm n) : PTm n := sum body (q*d) (data q o d c p zero)

theorem gauss_sum_without_parameter (q o d c p k : PTm n) :
    Γ ⊢[PRAAx] sum body (q*d) (data q o d c p k) ≐ gaussSum q o d c p := by
  ipra_qsum_congr [_live] using [gaussSum, data, shift_pairT, PTm.subst_mul]
  let sh (r : PTm n) := Syn.shift r
  simpa only [sh, Syn.shift, data, subst_pairT, PTm.subst_mul, PTm.subst_zero] using
    (body_at (sh q) (sh o) (sh d) (sh c) (sh p) (sh k) (var 0)).eqTrans
      (body_at (sh q) (sh o) (sh d) (sh c) (sh p) zero (var 0)).eqSymm

private theorem coefficient_radius (q o d c r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r (q*d)) :
    Γ ⊢[PRAAx] bounded (nativeTwist q o d c r) sampleRadius one := by
  have cap := native_coefficient_cap q o d c hq ho
  ipra_elim cap at r with [hr] using [coefficientCap, subst_nativeTwist, subst_bounded, sampleRadius]

theorem frequency_bounded (q o d c p k : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hH : Γ ⊢[PRAAx] le one (q*d)) :
    Γ ⊢[PRAAx] bounded (frequencySum q o d c p k) (transformRadius (q*d)) one := by
  refine qsum_bounded frequencyBody (q*d) (data q o d c p k) _ _ (le_refl one) ?_
  ipra_enter [hr] with [hq, ho, hH] using [data, subst_pairT, subst_count, PTm.subst_mul,
    sampleRadius, pw, subst_ap2, PTm.subst_num]
  let sh (r : PTm n) := Syn.shift r
  let r : PTm (n+1) := var 0
  let H := sh q*sh d
  have live : _ ⊢[PRAAx] le (rem (sh k*r) H) H :=
    le_of_lt (rem_lt' (Common.pos_of_one_le hH) (sh k*r))
  exact bound_congr (frequency_at (sh q) (sh o) (sh d) (sh c) (sh p) (sh k) r).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (coefficient_radius (sh q) (sh o) (sh d) (sh c) r hq ho hr)
      (root_sample_bounded (sh p) H (rem (sh k*r) H) hH live))

theorem gauss_sum_bounded (q o d c p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hH : Γ ⊢[PRAAx] le one (q*d)) :
    Γ ⊢[PRAAx] bounded (gaussSum q o d c p) (transformRadius (q*d)) one := by
  refine qsum_bounded body (q*d) (data q o d c p zero) _ _ (le_refl one) ?_
  ipra_enter [hr] with [hq, ho, hH] using [data, subst_pairT, subst_count, PTm.subst_mul,
    sampleRadius, pw, subst_ap2, PTm.subst_num]
  let sh (r : PTm n) := Syn.shift r
  let r : PTm (n+1) := var 0
  let H := sh q*sh d
  exact bound_congr (body_at (sh q) (sh o) (sh d) (sh c) (sh p) zero r).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (coefficient_radius (sh q) (sh o) (sh d) (sh c) r hq ho hr)
      (root_sample_bounded (sh p) H r hH (le_of_lt hr)))

def unitEnergyBudget (H : PTm n) : PTm n :=
  let M := sampleRadius
  let R := transformRadius H
  let E := multiplierBudget H
  (R*R)*productBudget + (E*(M*R)+R*E)

private theorem square_product (a b : PTm n) :
    Γ ⊢[PRAAx] normProduct (qmul a b) ≐ qmul (normProduct a) (normProduct b) :=
  (qmul_congr (.eqRefl _) (point_mul a b)).eqTrans (qmul_shuffle a b (point a) (point b))

/-- Multiplying by the actual unit coefficient preserves the squared
norm of the associated Fourier coefficient up to the character error. -/
theorem unit_frequency_energy (q o d c p k s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hk : Γ ⊢[PRAAx] lt k (q*d)) (hu : Γ ⊢[PRAAx] gcd k (q*d) ≐ one)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (normProduct (frequencySum q o d c p k)) (normProduct (gaussSum q o d c p))
      (unitEnergyBudget (q*d)) (unit s) := by
  let H := q*d
  let R := transformRadius H
  let E := multiplierBudget H
  let X := nativeTwist q o d c k
  let Y := frequencySum q o d c p k
  let τ := gaussSum q o d c p
  let Z := qmul X Y
  have qpos := Common.pos_of_two_le hq
  have hH : Γ ⊢[PRAAx] le one H :=
    Common.one_le_mul q d (Common.one_le_of_pos qpos) (le_trans (le_succ_self one) hd.andE₁)
  have hD := unit_positive (Γ := Γ) s
  have hY := frequency_bounded q o d c p k qpos ho hH
  have hτ := gauss_sum_bounded q o d c p qpos ho hH
  have hZ := bounded_product_one (coefficient_radius q o d c k qpos ho hk) hY
  have near : Γ ⊢[PRAAx] distanceBounded Z τ E (unit s) :=
    distance_congr (.eqRefl _) (gauss_sum_without_parameter q o d c p k) (.eqRefl _) (.eqRefl _)
      (gauss_unit_frequency q o d c p k s qpos ho hd odd hu hc)
  have pointNear := point_distance Z τ E (unit s) hD near
  have squares := product_distance Z τ (point Z) (point τ) E E (unit s) (sampleRadius*R) R
    hD near pointNear (point_bound _ _ _ (le_refl one) hZ) hτ
  have native := native_unit_square q o d c k s hq (Common.pos_of_two_le hd.andE₁) ho hu hc
  have ySquare := bounded_product_one hY (point_bound _ _ _ (le_refl one) hY)
  have scaled := distance_mul_left_one hD ySquare native
  have left := (qmul_commutative (Γ := Γ) (normProduct Y) (normProduct X)).eqTrans (square_product X Y).eqSymm
  have remove := qmul_one_right (Γ := Γ) (normProduct Y) (qmul_canonical _ _)
  have bridge := distance_congr left remove (.eqRefl _) (.eqRefl _) scaled
  exact distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD bridge) squares

#print axioms frequency_bounded
#print axioms gauss_sum_bounded
#print axioms unit_frequency_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussUnitEnergy
