import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiClockOrder

/-! Literal schedules for sampling the normalized CM Jacobi section.
Both points and the normalizing origin use the same computed truncation
and clocks, while the cofinal comparison covers other paid choices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiScheduled

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRootScheduleOrder (binary_length_mono)
open TerminalVacuumJacobiClockOrder (normalized_ready_mono)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiCofinal (head)
open TerminalVacuumJacobiLatticeLaw (displace multiplier)
open TerminalVacuumJacobiNormalizedCofinal (cost ready)
open TerminalVacuumJacobiNormalizedLaw (value value_at_origin normalized_lattice_shift)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tail (d E : PTm n) := head (cost d*E)

def coefficient (N d E : PTm n) :=
  TerminalVacuumJacobiFullCofinal.clock N d (cost d*E)+
    TerminalVacuumJacobiFullCofinal.clock one d (cost d*E)

def phase (N d E : PTm n) :=
  let r := coefficient N d E
  (phasePrecisionFloor r+phaseFloor n)+
    TerminalVacuumJacobiNormalizedLaw.clock (numerator d r) (denominator r) (succ (tail d E)) E

def gaussian (N d E : PTm n) :=
  let r := coefficient N d E
  let L := tail d E
  let K := succ L
  r+binaryLength (gaussianClock (numerator d r) (denominator r) L+two*numerator d r*(K*K))

def observation (N d E : PTm n) (a b : ZT n) :=
  let p := phase N d E
  let q := gaussian N d E
  let r := coefficient N d E
  let L := tail d E
  value p q p q N (numerator d r) (denominator r) (succ L) L a b

private theorem phase_origin (N d E : PTm n) : Γ ⊢[PRAAx] le (phaseFloor n) (phase N d E) :=
  le_trans (le_add_left _ _) (le_add_right _ _)

private theorem gaussian_origin (N d E : PTm n) :
    let r := coefficient N d E
    Γ ⊢[PRAAx] le (binaryLength (gaussianClock (numerator d r) (denominator r) (tail d E))) (gaussian N d E) := by
  intro r
  exact le_trans (binary_length_mono (le_add_right _ _)) (le_add_left _ _)

/-- Both actual windows and the nonvanishing origin meet all the original
guard formulas at the computed cutoff and computed observation clocks. -/
theorem paid (N d E : PTm n) :
    let L := tail d E
    let p := phase N d E
    let q := gaussian N d E
    Γ ⊢[PRAAx] ready p q p q (coefficient N d E) N d (succ L) L E := by
  intro L p q
  let F := cost d*E
  let r := coefficient N d E
  let K := succ L
  let G := gaussianClock (numerator d r) (denominator r) L
  let W := two*numerator d r*(K*K)
  let D := G+W
  have main := (binary_length_correct (Γ := Γ) D).andE₁
  have charge : Γ ⊢[PRAAx] le D (unit q) :=
    le_trans main (unit_monotone (le_add_left _ _))
  have phaseBudget : Γ ⊢[PRAAx] le (phasePrecisionFloor r) p :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have hr : Γ ⊢[PRAAx] le r q := le_add_right _ _
  have schedule (P : PTm n) (hP : Γ ⊢[PRAAx] le (TerminalVacuumJacobiFullCofinal.clock P d F) r) :
      Γ ⊢[PRAAx] TerminalVacuumJacobiFullCofinal.ready p q r P d K F := by
    have hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (TerminalVacuumJacobiFullCofinal.clock P d F)) p :=
      le_trans (add_le_add_right _ hP) phaseBudget
    exact .andI (le_succ_self L)
      (.andI hp (.andI (le_trans hP hr) (.andI hP (le_trans (le_add_left _ _) charge))))
  exact .andI (schedule N (le_add_right _ _))
    (.andI (schedule one (le_add_left _ _))
      (.andI (phase_origin N d E) (le_trans (le_add_right _ _) charge)))

/-- Every cofinal observation on the computed schedule takes the value
one at the origin using the literal reciprocal computation. -/
theorem at_origin (d E : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] observation one d E (ZT.ofNat zero) (ZT.ofNat zero) ≐ qone := by
  let r := coefficient one d E
  have h := coefficient_range d r hd
  exact value_at_origin (phase one d E) (gaussian one d E) (numerator d r) (denominator r) (tail d E)
    h.andE₁ h.andE₂.andE₁ (phase_origin one d E) (gaussian_origin one d E)

/-- At the computed observations the original lattice transport has one
reciprocal accuracy unit of error. -/
theorem lattice_shift (N d E : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] distanceBounded (observation N d E (displace N a u) (displace N b v))
      (qmul (multiplier (phase N d E) N a b u v) (observation N d E a b)) one E := by
  let r := coefficient N d E
  let L := tail d E
  let p := phase N d E
  let q := gaussian N d E
  have h := coefficient_range d r hd
  exact normalized_lattice_shift p q p q N (numerator d r) (denominator r) (succ L) L E a b u v
    hN h.andE₁ h.andE₂.andE₁ hE (phase_origin N d E) (gaussian_origin N d E) (le_add_left _ _)

/-- Computed observations at unrelated precisions meet any accuracy
paid by both computations. -/
theorem observations_close (N d E F H x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (he : Γ ⊢[PRAAx] le H E) (hf : Γ ⊢[PRAAx] le H F) :
    Γ ⊢[PRAAx] distanceBounded (observation N d E a b) (observation N d F a b) one H := by
  let p := phase N d E
  let p' := phase N d F
  let q := gaussian N d E
  let q' := gaussian N d F
  let r := coefficient N d E
  let r' := coefficient N d F
  let L := tail d E
  let L' := tail d F
  exact TerminalVacuumJacobiNormalizedCofinal.cofinal p p' q q' p p' q q' r r' N d
    (succ L) (succ L') L L' H x a b hN hd hH
    (normalized_ready_mono p q p q r N d (succ L) L H E he (paid N d E))
    (normalized_ready_mono p' q' p' q' r' N d (succ L') L' H F hf (paid N d F))

#print axioms paid
#print axioms at_origin
#print axioms lattice_shift
#print axioms observations_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiScheduled
