import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanModeCollapse

/-! The full relative-trace projector on one monomial, with exact
Ramanujan coefficients and an explicit finite phase budget. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanProjector

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (column column_entry column_sum_at columnFirst fubini rowFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumCyclotomicPowers (cap)
open TerminalVacuumRamanujanMobius (trace unitBody unit_at)
open TerminalVacuumRamanujanModeCollapse (impulse rowBudget modeled_total)
open TerminalVacuumRamanujanModeMatrix (data subst_data matrix matrix_at pairBudget total_distance)
open TerminalVacuumRamanujanModeProduct (mode subst_mode mode_bound)
open TerminalVacuumRamanujanSchedule (phase subst_phase)
open TerminalVacuumZetaCoordinate (arithmetic subst_arithmetic exponent subst_exponent subst_trace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term (sampled : Bool) (p P A i k : PTm n) := qmul
  (if sampled then trace p P (exponent P k i) else arithmetic P k i) (mode p P (succ A) k)

def body (sampled : Bool) : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (var 1)
  term sampled (fstT l) (sndT l) (fstT r) (sndT r) (var 0)

def projector (sampled : Bool) (p P A i : PTm n) := sum (body sampled) P (data p P A i)

def clock (P t : PTm n) := phase P t+phasePrecisionFloor t

def error (P : PTm n) := P*cap+P*(P*pairBudget)+P*rowBudget P

private theorem subst_term {m : ℕ} (σ : Fin n → PTm m) (sampled : Bool) (p P A i k : PTm n) :
    Syn.subst σ (term sampled p P A i k) =
      term sampled (Syn.subst σ p) (Syn.subst σ P) (Syn.subst σ A) (Syn.subst σ i) (Syn.subst σ k) := by
  cases sampled <;> simp only [term,Bool.false_eq_true,if_false,if_true,subst_qmul,
    subst_trace,subst_exponent,subst_arithmetic,subst_mode,PTm.subst_succ]

theorem body_at (sampled : Bool) (p P A i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (body sampled) k (data p P A i) ≐ term sampled p P A i k := by
  simp only [body,inst2,subst_term,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have l := fst_pair (Γ := Γ) (pairT p P) (pairT A i)
  have r := snd_pair (Γ := Γ) (pairT p P) (pairT A i)
  ipra_congr (term sampled (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [l.fstE,l.sndE,r.fstE,r.sndE,.eqRefl k] using [subst_term]

private theorem factored_column (p P A i k : PTm n) :
    Γ ⊢[PRAAx] column (matrix false) k P (data p P A i) ≐ term true p P A i k := by
  let x := TerminalVacuumRamanujanMobius.data p P (exponent P k i)
  let y := mode p P (succ A) k
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody unitBody) P (pairT y x)).eqTrans
    ((sum_multiply unitBody y P x).eqTrans (qmul_commutative _ _))
  ipra_qsum_congr [_hj] using [x,y,subst_data,subst_exponent,subst_mode,
    TerminalVacuumRamanujanMobius.subst_data]
  ipra_scope j sh Δ
  have left := matrix_at (Γ := Δ) false (sh p) (sh P) (sh A) (sh i) j (sh k)
  simpa only [Δ,j,sh,Syn.shift] using
    left.eqTrans ((qmul_commutative _ _).eqTrans
      (qmul_congr (.eqRefl _) (unit_at (sh p) (sh P) (exponent (sh P) (sh k) (sh i)) j).eqSymm))

/-- The exact finite Fubini exchange on the original sampled matrix. -/
theorem sampled_fold (p P A i : PTm n) :
    Γ ⊢[PRAAx] rowFirst (matrix false) P P (data p P A i) ≐ projector true p P A i := by
  have columns : Γ ⊢[PRAAx] columnFirst (matrix false) P P (data p P A i) ≐ projector true p P A i := by
    unfold columnFirst projector
    ipra_qsum_congr [_hk] using [subst_data]
    ipra_scope k sh Δ
    simpa only [Δ,k,sh,Syn.shift] using
      (factored_column (Γ := Δ) (sh p) (sh P) (sh A) (sh i) k).eqTrans
        (body_at true (sh p) (sh P) (sh A) (sh i) k).eqSymm
  have exchange : Γ ⊢[PRAAx] rowFirst (matrix false) P P (data p P A i) ≐
      columnFirst (matrix false) P P (data p P A i) :=
    GaussianRationalFubini.fubini (matrix false) P P (data p P A i)
  exact exchange.eqTrans columns

private theorem subst_cap {m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (cap : PTm n) = (cap : PTm m) := by
  simp only [cap,pw,subst_ap2,PTm.subst_num]

private theorem sampled_distance (p P A i t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (phase P t) p) :
    Γ ⊢[PRAAx] distanceBounded (projector true p P A i) (projector false p P A i)
      (P*cap) (unit t) := by
  ipra_qsum_dist cap (unit t) [_hk] with [hP,late] using [projector,subst_data,subst_cap,subst_phase,subst_unit,one]
  ipra_scope k sh Δ
  let p' := sh p
  let P' := sh P
  let A' := sh A
  let i' := sh i
  let t' := sh t
  have sample := TerminalVacuumRamanujanTrace.observed_at p' P' (exponent P' k i') t' hP late
  have factor := mode_bound p' P' (succ A') k hP
  exact distance_congr ((qmul_commutative _ _).eqTrans (body_at true p' P' A' i' k).eqSymm)
    ((qmul_commutative _ _).eqTrans (body_at false p' P' A' i' k).eqSymm)
    (Common.mul_one_right _) (.eqRefl _) (distance_mul_left_one (unit_positive t') factor sample)

/-- The trace coefficients of a monomial reproduce that monomial
times P at every primitive native phase. -/
theorem exact_projector_at (p P A i t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hA : Γ ⊢[PRAAx] lt A P) (cop : Γ ⊢[PRAAx] gcd (succ A) P ≐ one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) t)
    (late : Γ ⊢[PRAAx] le (clock P t) p) :
    Γ ⊢[PRAAx] distanceBounded (projector false p P A i) (impulse p P A i)
      (error P) (unit t) := by
  have hD := unit_positive (Γ := Γ) t
  have capTrace := sampled_distance p P A i t hP (le_trans (le_add_right _ _) late)
  have phaseLate : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p := le_trans (le_add_left _ _) late
  have first := distance_congr (.eqRefl _) (sampled_fold p P A i).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD capTrace)
  have second := total_distance p P A i t hP phaseLate
  have third := modeled_total p P A i t hP hA cop sep phaseLate
  exact distance_triangle_same _ _ _ _ _ _ hD (distance_triangle_same _ _ _ _ _ _ hD first second) third

#print axioms sampled_fold
#print axioms exact_projector_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanProjector
