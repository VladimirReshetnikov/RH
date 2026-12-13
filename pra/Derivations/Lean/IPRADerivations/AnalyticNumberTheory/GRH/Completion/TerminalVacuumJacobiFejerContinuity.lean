import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerFixedHeadPayment
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.AlgebraTactics

/-! The cofinal Fejér clock pays all angular and kernel mass errors for
an arbitrary bounded cyclic row with a local modulus at its seam. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerContinuity

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootComplement (complementProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianCyclicRootChord (denominator reserve)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalHorner (canonical)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaFejerApproximation (convolution rowControls convolution_approximation)
open TwistThetaFejerCyclicSupport (farWeightNumerator cyclic_kernel_far)
open TwistThetaFejerGridMass (real_kernel_at)
open TwistThetaGaussParseval (gramBudget)
open TwistThetaGaussianPeriodizedFejer (phaseBudget subst_phaseBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def massCost (t P M A : PTm n) : PTm n := A*((M*M)*gramBudget P)*unit t

def chordCost (P : PTm n) : PTm n := (two*denominator P)*(one+pw (num 3) (num 8)*two)

def wrapCost (H : PTm n) : PTm n := (two*denominator H)*complementProductBudget

def cost (t P M H A : PTm n) : PTm n :=
  (reserve P+chordCost P)+((wrapCost H+M*cyclicProductBudget)+massCost t P M A)

def accuracy (t P M H A : PTm n) : PTm n :=
  separationPrecision P+binaryLength (cost t P M H A)

theorem phase_funded (p t P M H A : PTm n)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (accuracy t P M H A)) p) :
    Γ ⊢[PRAAx] phaseBudget p (accuracy t P M H A) P M H ⋏
      le (massCost t P M A) (unit (accuracy t P M H A)) := by
  let L := cost t P M H A
  let K := unit (accuracy t P M H A)
  have paid : Γ ⊢[PRAAx] le L K := le_trans (binary_length_correct L).andE₁
    (GaussianExponentialReference.unit_monotone (le_add_left _ _))
  have h₁ : Γ ⊢[PRAAx] le (reserve P) L := le_trans (le_add_right _ _) (le_add_right _ _)
  have h₂ : Γ ⊢[PRAAx] le (chordCost P) L := le_trans (le_add_left _ _) (le_add_right _ _)
  have h₃ : Γ ⊢[PRAAx] le (wrapCost H) L := le_trans (le_add_right _ _)
    (le_trans (le_add_right _ _) (le_add_left _ _))
  have h₄ : Γ ⊢[PRAAx] le (M*cyclicProductBudget) L := le_trans (le_add_left _ _)
    (le_trans (le_add_right _ _) (le_add_left _ _))
  exact .andI (.andI hp (.andI (le_trans h₁ paid) (.andI (le_trans h₂ paid)
    (.andI (le_trans h₃ paid) (le_trans h₄ paid))))) (le_trans (le_trans (le_add_left _ _) (le_add_left _ _)) paid)

/-- Small variation need only hold in the two portions of the angular collar. -/
def nearRows (f : PTm 2) (P H x v A E B : PTm n) : Fm PTm n :=
  let sh := fun (q : PTm n) => Syn.shift q
  let r : PTm (n+1) := var 0
  .all (lt r (sh P) ⟶ bounded (inst2 f r (sh x)) (sh A) one ⋏
    ((le (r*sh H) (sh P) ⋎ le ((monus (sh P) r)*sh H) (sh P)) ⟶
      distanceBounded (inst2 f r (sh x)) (sh v) (sh E) (sh B)))
ipra_subst nearRows [Syn.subst_shift, Syn.shift_subst]


private theorem row_control (f : PTm 2) (p s P M H x v A E B r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] le one H)
    (hr : Γ ⊢[PRAAx] lt r P)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H)
    (cap : Γ ⊢[PRAAx] bounded (inst2 f r x) A one) (hv : Γ ⊢[PRAAx] bounded v A one)
    (near : Γ ⊢[PRAAx] (le (r*H) P ⋎ le ((monus P r)*H) P) ⟶
      distanceBounded (inst2 f r x) v E B) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f r x) v (two*A) one ⋏
      (distanceBounded (inst2 f r x) v E B ⋎ RationalArgmin.rationalLE
        (inst2 TwistThetaFejerGridMass.realKernelBody r (TwistThetaFejerGridMass.data p P M))
        (GaussianEuclideanDistanceName.fraction (farWeightNumerator H) M)) := by
  refine .andI ?_ ?_
  · exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (MetricTactics.bounded_difference_same (le_refl one) cap hv)
  · ipra_rcases le_total (r*H) P as left | away with [hP, hM, hH, hr, budget, near]
    · exact .orI₁ (near.impE (.orI₁ left))
    · ipra_rcases le_total ((monus P r)*H) P as right | away' with [hP, hM, hH, hr, budget, near, away]
      · exact .orI₁ (near.impE (.orI₂ right))
      · have far := cyclic_kernel_far p s P M r H zero zero hP hM hH hr away away' budget.andE₁
          budget.andE₂.andE₁ budget.andE₂.andE₂.andE₁ budget.andE₂.andE₂.andE₂.andE₁ budget.andE₂.andE₂.andE₂.andE₂
        exact .orI₂ (RationalArgmin.rationalLE_congr (real_kernel_at p P M r).eqSymm (.eqRefl _) far)

private theorem near_at (f : PTm 2) (P H x v A E B r : PTm n)
    (rows : Γ ⊢[PRAAx] nearRows f P H x v A E B) (hr : Γ ⊢[PRAAx] lt r P) :
    Γ ⊢[PRAAx] bounded (inst2 f r x) A one ⋏
      ((le (r*H) P ⋎ le ((monus P r)*H) P) ⟶ distanceBounded (inst2 f r x) v E B) := by
  have inst : Γ ⊢[PRAAx] lt r P ⟶ bounded (inst2 f r x) A one ⋏
      ((le (r*H) P ⋎ le ((monus P r)*H) P) ⟶ distanceBounded (inst2 f r x) v E B) := by
    simpa only [nearRows, Fm.subst_imp, Fm.subst_and, Fm.subst_or, subst_lt, subst_le, subst_bounded,
      subst_distanceBounded, subst_inst2, PTm.subst_mul, PTm.subst_monus, Syn.subst_var, one, PTm.subst_succ, PTm.subst_zero,
      Syn.inst_zero, Syn.subst_inst_shift] using rows.allE r
  exact inst.impE hr

/-- Pay the convolution uniformly from the local variation at the
circular seam and a single radius valid on the entire grid. -/
theorem convolution_from_modulus (f : PTm 2) (p t P M H x v A E B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (size : Γ ⊢[PRAAx] le M P) (cv : Γ ⊢[PRAAx] canonical v)
    (hv : Γ ⊢[PRAAx] bounded v A one)
    (clock : Γ ⊢[PRAAx] le (phasePrecisionFloor (accuracy t P M H A)) p)
    (localPay : Γ ⊢[PRAAx] le (E*unit t) (num 3*B))
    (far : Γ ⊢[PRAAx] le (farWeightNumerator H*(two*A)*unit t) M)
    (rows : Γ ⊢[PRAAx] nearRows f P H x v A E B) :
    Γ ⊢[PRAAx] distanceBounded (convolution f p P M x) v (num 8) (unit t) := by
  let s := accuracy t P M H A
  have funded := phase_funded p t P M H A clock
  have budget : Γ ⊢[PRAAx] phaseBudget p s P M H := funded.andE₁
  have allRows : Γ ⊢[PRAAx] rowControls f p P M x v E B (two*A) one (farWeightNumerator H) M := by
    ipra_enter [hr] with [hP, hM, hH, budget, hv, rows] using [Syn.shift, subst_phaseBudget,
      subst_nearRows, TwistThetaFejerCyclicSupport.subst_farWeightNumerator, TwistThetaFejerGridMass.subst_data,
      PTm.subst_mul]
    let sh (q : PTm n) := Syn.shift q
    have h := near_at f (sh P) (sh H) (sh x) (sh v) (sh A) (sh E) (sh B) (var 0) rows hr
    exact row_control f (sh p) (sh s) (sh P) (sh M) (sh H) (sh x) (sh v) (sh A) (sh E) (sh B)
      (var 0) hP hM hH hr budget h.andE₁ hv h.andE₂
  have hs : Γ ⊢[PRAAx] le (separationPrecision P) s := le_add_right _ _
  have raw := convolution_approximation f p P M x v s E B (two*A) one (farWeightNumerator H) M A one
    hP hM size hs clock hB (le_refl one) hM (le_refl one) cv hv allRows
  exact TwistThetaFejerFixedHeadPayment.convolution_paid _ _ s t P M H A E B hP hM hA hB localPay far funded.andE₂ raw

#print axioms phase_funded
#print axioms convolution_from_modulus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerContinuity
