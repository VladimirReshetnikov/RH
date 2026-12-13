import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiModeRecurrence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPhaseName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiTransitionName

/-! The finite origin coefficients and their adjacent multipliers
read the same native rotated decay names at their own arguments. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCofinalMode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range subst_remainder)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation subst_observation)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiplyModulus product_distance)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeSamples (rotation)
open TerminalVacuumJacobiModeRecurrence (stepTime step)
open TerminalVacuumJacobiOrigin (odd term time timeDenominator)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiTransitionName (radialData radial_name against_radial_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)
local notation "tF" => TerminalVacuumJacobiTransitionName.nameF
local notation "pF" => TerminalVacuumJacobiPhaseName.nameF
local notation "P" => phaseOrder (one : PTm n)

def gaussianData (d S : PTm n) := radialData (num 4) S d
def phaseData (S : PTm n) := TerminalVacuumJacobiPhaseName.data P (remainder (ZT.ofNat S) P)
def nameF : PR 2 := multiplyF tF pF
def data (d S : PTm n) := multiplyData tF pF (gaussianData d S) (phaseData S)
def sample (p q c e S : PTm n) := qmul (observation (c*S) (timeDenominator e) q) (rotation p one (ZT.ofNat S))
def budget (d S : PTm n) :=
  multiplyModulus tF pF (gaussianData d S) (phaseData S)+one+
    (TerminalVacuumJacobiTransitionName.budget d S*C+two*productBudget)
def modeArgument (j : PTm n) := odd j*odd j

ipra_subst gaussianData
ipra_subst phaseData [subst_remainder,ZT.subst_ofNat]
ipra_subst data
ipra_subst budget [productBudget,pw]
ipra_subst modeArgument

private theorem p_positive : Γ ⊢[PRAAx] le one P := order_positive one (le_refl one)
private theorem r_bound (S : PTm n) : Γ ⊢[PRAAx] le (remainder (ZT.ofNat S) P) P :=
  le_of_lt (remainder_range _ _ p_positive)

private theorem g_name (d S : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) : Γ ⊢[PRAAx] pointCN tF (gaussianData d S) :=
  radial_name (num 4) S d (by ipra_le!) hd

private theorem p_name (S : PTm n) : Γ ⊢[PRAAx] pointCN pF (phaseData S) :=
  TerminalVacuumJacobiPhaseName.point_name _ _ p_positive (r_bound S)

theorem point_name (d S : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN nameF (data d S) :=
  multiply_fast _ _ _ _ (g_name d S hd) (p_name S)

private theorem phase_bound (j S : PTm n) : Γ ⊢[PRAAx] bounded (ap2 pF j (phaseData S)) C one := by
  let r := remainder (ZT.ofNat S) P
  let p := phasePrecisionFloor (TerminalVacuumJacobiPhaseName.snapshot j)
  exact bound_congr (TerminalVacuumJacobiPhaseName.name_at P r j).eqSymm (.eqRefl _) (.eqRefl _)
    (root_sample_bounded p P r p_positive (r_bound S))

private theorem denominator_congr (a q e : PTm n) :
    Γ ⊢[PRAAx] observation a (e*num 4) q ≐ observation a (timeDenominator e) q := by
  unfold timeDenominator
  ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl a,mul_comm _ _,.eqRefl q] using [subst_observation]

theorem sample_bound (p q c e S : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] bounded (sample p q c e S) (two*C) one := by
  have D := Common.one_le_mul (num 4) e (by ipra_le!) he
  exact bounded_product_one_right (le_refl one) (observation_bound q (c*S) (timeDenominator e) D)
    (root_sample_bounded p P _ p_positive (r_bound S))

/-- The native mode accepts external phase, Taylor, and CM clocks
at the specified common accuracy. -/
theorem against_sample (p q d r S j k : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p) (hq : Γ ⊢[PRAAx] le j q)
    (hr : Γ ⊢[PRAAx] le j r) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF k (data d S)) (sample p q (numerator d r) (denominator r) S)
      (budget d S) (unit j) := by
  let e := denominator r
  let c := numerator d r
  let rem := remainder (ZT.ofNat S) P
  let T := observation (c*S) (timeDenominator e) q
  let A := TerminalVacuumJacobiTransitionName.budget d S
  have hu := unit_positive (Γ := Γ) j
  have hD := Common.one_le_mul (num 4) e (by ipra_le!) (coefficient_range d r hd).andE₁
  have paid := GaussianExponentialReference.unit_monotone hk
  have start := multiply_sample_error tF pF (gaussianData d S) (phaseData S) k (g_name d S hd) (p_name S)
  have start' := distance_radius_mono_den hu paid start
  have radial := against_radial_name q r (num 4) S d j k (by ipra_le!) hd hr hq hk
  have decay := distance_congr (denominator_congr (c*S) q e) (.eqRefl _) (.eqRefl _) (.eqRefl _) radial
  have angle := TerminalVacuumJacobiPhaseName.against_name p P rem j k p_positive (r_bound S) hp hk
  have comp := product_distance _ T _ _ A productBudget _ C two hu
    (distance_symmetric _ _ _ _ hu decay) (distance_symmetric _ _ _ _ hu angle)
    (phase_bound k S) (observation_bound q (c*S) (timeDenominator e) hD)
  exact distance_triangle_same _ _ _ _ _ _ hu start' comp

theorem for_term (p q d r j k v : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p) (hq : Γ ⊢[PRAAx] le j q)
    (hr : Γ ⊢[PRAAx] le j r) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF k (data d (modeArgument v)))
      (term p q (numerator d r) (denominator r) v) (budget d (modeArgument v)) (unit j) :=
  against_sample p q d r (modeArgument v) j k hd hp hq hr hk

theorem for_step (p q d r j k v : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p) (hq : Γ ⊢[PRAAx] le j q)
    (hr : Γ ⊢[PRAAx] le j r) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF k (data d (stepTime v)))
      (step p q (numerator d r) (denominator r) v) (budget d (stepTime v)) (unit j) :=
  against_sample p q d r (stepTime v) j k hd hp hq hr hk

#print axioms point_name
#print axioms against_sample
#print axioms for_term
#print axioms for_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCofinalMode
