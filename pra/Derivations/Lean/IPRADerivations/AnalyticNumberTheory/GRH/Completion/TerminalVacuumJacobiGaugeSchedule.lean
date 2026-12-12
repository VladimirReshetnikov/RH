import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeNormalized
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPointName

/-! Compute all observations for the damped holomorphic window. Higher
phase and Gaussian clocks pay the gauge at the original cutoff and the
same CM coefficient and origin snapshots. The native point name can be
observed at an independent precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiClockOrder (normalized_ready_mono)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue value_comparison gaugeCap gauge_bound)
open TerminalVacuumJacobiGaugeSamples (gauge)
open TerminalVacuumJacobiGaugeWindow (rowBudget)
open TerminalVacuumJacobiNormalizedLaw (value)
open TerminalVacuumJacobiOriginApartUniform (cap)
open TerminalVacuumJacobiPointName (nameF data name_at)
open TerminalVacuumJacobiScheduled (tail phase gaussian coefficient paid observation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clock (d E : PTm n) := binaryLength (cap d*(succ (tail d E)*rowBudget)*E)

def latePhase (N d E : PTm n) := phase N d E+phasePrecisionFloor (clock d E)
def lateGaussian (N d E : PTm n) := gaussian N d E+clock d E

def gaugeObservation (N d E H : PTm n) (a b : ZT n) :=
  let r := coefficient N d E
  gauge (latePhase N d E) (lateGaussian N d E) N (numerator d r) (denominator r) H a b

def seriesObservation (N d E H : PTm n) (a b : ZT n) :=
  let r := coefficient N d E
  let L := tail d E
  holomorphicValue (latePhase N d E) (lateGaussian N d E) (phase N d E) (gaussian N d E)
    N (numerator d r) (denominator r) H (succ L) L a b

private theorem late_paid (N d E : PTm n) :
    let L := tail d E
    let r := coefficient N d E
    Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedCofinal.ready
      (latePhase N d E) (lateGaussian N d E) (phase N d E) (gaussian N d E) r N d (succ L) L E := by
  intro L r
  have h := paid (Γ := Γ) N d E
  ipra_obtain ⟨row,orig,pOrig,qOrig⟩ := h
  ipra_obtain ⟨hK,hp,hq,hr,hour⟩ := row
  have moreP : Γ ⊢[PRAAx] le (phase N d E) (latePhase N d E) := le_add_right _ _
  have moreQ : Γ ⊢[PRAAx] le (gaussian N d E) (lateGaussian N d E) := le_add_right _ _
  exact .andI (.andI hK (.andI (le_trans hp moreP) (.andI (le_trans hq moreQ)
    (.andI hr (le_trans hour (unit_monotone moreQ)))))) (.andI orig (.andI pOrig qOrig))

/-- The literally scheduled holomorphic series evaluates the gauged
original native point name. Both accuracy schedules may advance
independently above the requested comparison precision. -/
theorem against_name (N d E H j A : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hA : Γ ⊢[PRAAx] le one A)
    (hE : Γ ⊢[PRAAx] le A E) (hj : Γ ⊢[PRAAx] le A (unit j)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (gaugeObservation N d E H a b) (ap2 nameF j (data N d a b)))
      (seriesObservation N d E H a b) (gaugeCap+one) A := by
  let L := tail d E
  let K := succ L
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  let p := latePhase N d E
  let q := lateGaussian N d E
  let g := phase N d E
  let v := gaussian N d E
  let t := clock d E
  let F := unit j
  let s := coefficient N d F
  let L' := tail d F
  let p' := phase N d F
  let q' := gaussian N d F
  let G := gauge p q N c e H a b
  have base := late_paid (Γ := Γ) N d E
  have extra := TerminalVacuumJacobiNormalizedCofinal.cofinal p' p q' q p' g q' v s r N d (succ L') K L' L A zero
    a b hN hd hA (normalized_ready_mono p' q' p' q' s N d (succ L') L' A F hj (paid N d F))
    (normalized_ready_mono p q g v r N d K L A E hE base)
  have he := (coefficient_range d r hd).andE₁
  have scaled := distance_mul_left_one hA (gauge_bound p q N c e H a b hN he) extra
  have raw := value_comparison p q g v N d r H K L t a b hN hd (le_add_left _ _) (le_add_left _ _)
    base.andE₂.andE₂.andE₁ base.andE₂.andE₂.andE₂
  have due := (binary_length_correct (Γ := Γ) (cap d*(K*rowBudget)*E)).andE₁
  have radius := distance_radius_mono _ _ _ _ _ _ (unit_positive t) (le_trans hA hE)
    (le_congr (.eqRefl _) (one_mul _).eqSymm due) raw
  exact distance_congr (qmul_congr (.eqRefl G) (name_at j N d a b).eqSymm) (.eqRefl _)
    (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hA scaled (distance_radius_mono_den hA hE radius))

#print axioms against_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeSchedule
