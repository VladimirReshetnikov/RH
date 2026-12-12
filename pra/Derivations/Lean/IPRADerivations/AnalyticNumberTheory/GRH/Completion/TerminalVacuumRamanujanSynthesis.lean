import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanProjector
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! The relative-trace synthesis of an arbitrary original coefficient
prefix uses each exact signed shifted trace once. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanSynthesis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row row_entry row_sum_at rowFirst column column_entry column_sum_at columnFirst fubini)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open TerminalVacuumRamanujanModeProduct (mode subst_mode)
open TerminalVacuumRamanujanModeCollapse (impulse subst_impulse rowBudget subst_rowBudget)
open TerminalVacuumRamanujanModeMatrix (pairBudget subst_pairBudget)
open TerminalVacuumRamanujanProjector (projector body_at exact_projector_at clock error)
open TerminalVacuumZetaCoordinate (numerator exactBody arithmetic subst_arithmetic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P A x : PTm n) := pairT (pairT p P) (pairT A x)

def entry (f : PTm 2) (p P A x i k : PTm n) :=
  qmul (inst2 f i x) (qmul (arithmetic P k i) (mode p P (succ A) k))

def matrix (f : PTm 2) : PTm 3 :=
  let l := fstT (var 2)
  let r := sndT (var 2)
  entry f (fstT l) (sndT l) (fstT r) (sndT r) (var 0) (var 1)

def synthesisTerm (f : PTm 2) (p P A N x k : PTm n) :=
  qmul (numerator f P k N x) (mode p P (succ A) k)

def synthesisBody (f : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let l := fstT z
  let r := sndT z
  synthesisTerm f (fstT l) (sndT l) (fstT r) (sndT (var 1)) (sndT r) (var 0)

def synthesis (f : PTm 2) (p P A N x : PTm n) :=
  sum (synthesisBody f) P (pairT (data p P A x) N)

def valueTerm (f : PTm 2) (p P A x i : PTm n) :=
  qmul (inst2 f i x) (mode p P (succ A) i)

def valueBody (f : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (var 1)
  valueTerm f (fstT l) (sndT l) (fstT r) (sndT r) (var 0)

def value (f : PTm 2) (p P A N x : PTm n) := sum (valueBody f) N (data p P A x)

ipra_subst data
ipra_subst entry [subst_qmul,subst_arithmetic,subst_mode]
ipra_subst numerator [GaussianRationalFiniteSum.subst_sum,TerminalVacuumZetaCoordinate.subst_data]
ipra_subst synthesisTerm [subst_qmul,subst_numerator,subst_mode]
ipra_subst valueTerm [subst_qmul,subst_mode]
ipra_subst error [subst_pairBudget,subst_rowBudget,TerminalVacuumCyclotomicPowers.cap,pw,subst_ap2,PTm.subst_num]
ipra_subst clock [TerminalVacuumRamanujanSchedule.subst_phase,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]

private theorem matrix_at (f : PTm 2) (p P A x i k : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix f) i k (data p P A x) ≐ entry f p P A x i k := by
  simp only [matrix,inst3,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  unfold data
  have h := fst_pair (Γ := Γ) (pairT p P) (pairT A x)
  have r := snd_pair (Γ := Γ) (pairT p P) (pairT A x)
  ipra_congr (entry f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [h.fstE,h.sndE,r.fstE,r.sndE,.eqRefl i,.eqRefl k] using [subst_entry]

private theorem synthesis_at (f : PTm 2) (p P A N x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (synthesisBody f) k (pairT (data p P A x) N) ≐ synthesisTerm f p P A N x k := by
  simp only [synthesisBody,inst2,subst_synthesisTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have outer := fst_pair (Γ := Γ) (pairT (pairT p P) (pairT A x)) N
  have l := (congrFst outer).eqTrans (fst_pair (pairT p P) (pairT A x))
  have r := (congrSnd outer).eqTrans (snd_pair (pairT p P) (pairT A x))
  ipra_congr (synthesisTerm f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [l.fstE,l.sndE,r.fstE,snd_pair (pairT (pairT p P) (pairT A x)) N,r.sndE,.eqRefl k] using [subst_synthesisTerm]

private theorem value_at (f : PTm 2) (p P A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody f) i (data p P A x) ≐ valueTerm f p P A x i := by
  simp only [valueBody,inst2,subst_valueTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have l := fst_pair (Γ := Γ) (pairT p P) (pairT A x)
  have r := snd_pair (Γ := Γ) (pairT p P) (pairT A x)
  ipra_congr (valueTerm f (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [l.fstE,l.sndE,r.fstE,r.sndE,.eqRefl i] using [subst_valueTerm]

private theorem exact_at (f : PTm 2) (P k x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody f) i (TerminalVacuumZetaCoordinate.data P k x) ≐
      qmul (inst2 f i x) (arithmetic P k i) := by
  ipra_eval [exactBody,TerminalVacuumZetaCoordinate.data,subst_arithmetic]
  exact qmul_congr (congrInst2 f (.eqRefl i) (snd_pair (pairT P k) x)) (.eqRefl _)

private theorem factored_column (f : PTm 2) (p P A N x k : PTm n) :
    Γ ⊢[PRAAx] column (matrix f) k N (data p P A x) ≐ synthesisTerm f p P A N x k := by
  let w := mode p P (succ A) k
  let y := TerminalVacuumZetaCoordinate.data P k x
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody (exactBody f)) N (pairT w y)).eqTrans
    ((sum_multiply (exactBody f) w N y).eqTrans (qmul_commutative _ _))
  ipra_qsum_congr [_hi] using [w,y,subst_data,subst_mode,TerminalVacuumZetaCoordinate.subst_data]
  ipra_scope i sh Δ
  have e := matrix_at (Γ := Δ) f (sh p) (sh P) (sh A) (sh x) i (sh k)
  simpa only [Δ,i,sh,Syn.shift] using
    e.eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_commutative _ _).eqTrans
      (qmul_congr (.eqRefl _) (exact_at f (sh P) (sh k) (sh x) i).eqSymm)))

private theorem factored_row (f : PTm 2) (p P A x i : PTm n) :
    Γ ⊢[PRAAx] row (matrix f) i P (data p P A x) ≐ qmul (inst2 f i x) (projector false p P A i) := by
  let w := inst2 f i x
  let y := TerminalVacuumRamanujanModeMatrix.data p P A i
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody (TerminalVacuumRamanujanProjector.body false)) P (pairT w y)).eqTrans
    (sum_multiply (TerminalVacuumRamanujanProjector.body false) w P y)
  ipra_qsum_congr [_hk] using [w,y,subst_data,TerminalVacuumRamanujanModeMatrix.subst_data]
  ipra_scope k sh Δ
  have e := matrix_at (Γ := Δ) f (sh p) (sh P) (sh A) (sh x) (sh i) k
  simpa only [Δ,k,sh,Syn.shift] using
    e.eqTrans (qmul_congr (.eqRefl _) (body_at false (sh p) (sh P) (sh A) (sh i) k).eqSymm)

theorem from_columns (f : PTm 2) (p P A N x : PTm n) :
    Γ ⊢[PRAAx] columnFirst (matrix f) N P (data p P A x) ≐ synthesis f p P A N x := by
  unfold columnFirst synthesis
  ipra_qsum_congr [_hk] using [subst_data]
  ipra_scope k sh Δ
  simpa only [Δ,k,sh,Syn.shift] using
    (factored_column (Γ := Δ) f (sh p) (sh P) (sh A) (sh N) (sh x) k).eqTrans
      (synthesis_at f (sh p) (sh P) (sh A) (sh N) (sh x) k).eqSymm

theorem expanded_distance (f : PTm 2) (p P A N x B t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] lt A P)
    (action : Γ ⊢[PRAAx] gcd (succ A) P ≐ one)
    (sep : Γ ⊢[PRAAx] le (CharacterRootSeparation.separationPrecision P) t)
    (late : Γ ⊢[PRAAx] le (clock P t) p)
    (coeff : Γ ⊢[PRAAx] summandsBounded f N x B one) :
    Γ ⊢[PRAAx] distanceBounded (synthesis f p P A N x) (qmul (naturalPoint P) (value f p P A N x))
      (N*(B*error P)) (unit t) := by
  let M := matrix f
  let y := data p P A x
  let D := unit t
  have right := sum_multiply (Γ := Γ) (valueBody f) (naturalPoint P) N y
  have exchange : Γ ⊢[PRAAx] rowFirst M N P y ≐ columnFirst M N P y :=
    GaussianRationalFubini.fubini (Γ := Γ) M N P y
  have left := exchange.eqTrans (from_columns f p P A N x)
  refine distance_congr left right (.eqRefl _) (.eqRefl _) ?_
  unfold rowFirst
  apply QSumTactics.qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive t)
  ipra_enter [hi] with [hP,hA,sep,late,coeff] using [y,subst_data,D,subst_unit,subst_error,subst_clock,
    subst_naturalPoint,TwistThetaGaussParseval.subst_separation_precision,subst_summandsBounded,one,
    LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd']
  ipra_scope i sh Δ
  let P' := sh P
  let N' := sh N
  let x' := sh x
  let p' := sh p
  let A' := sh A
  let t' := sh t
  let w := inst2 f i x'
  let y' := data p' P' A' x'
  let C := mode p' P' (succ A') i
  have unitAct : Δ ⊢[PRAAx] gcd (succ A') P' ≐ one := by
    simpa only [Δ,sh,Fm.shift,Fm.subst_eq,LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
      A',P',Syn.shift,PTm.subst_succ,one,PTm.subst_zero] using action.shift.wk
  have mul := distance_mul_left_one (unit_positive t')
    (summand_bound_at f N' x' (sh B) one i coeff hi)
    (exact_projector_at p' P' A' i t' hP hA unitAct sep late)
  have read₁ := (row_sum_at (Γ := Δ) (matrix f) i P' y').eqTrans (factored_row f p' P' A' x' i)
  have read₂ : Δ ⊢[PRAAx] inst2 (multiplyBody (valueBody f)) i (pairT (naturalPoint P') y') ≐
      qmul w (impulse p' P' A' i) := by
    refine (multiply_body_at (valueBody f) (naturalPoint P') i y').eqTrans ?_
    refine (qmul_congr (.eqRefl _) (value_at f p' P' A' x' i)).eqTrans ?_
    exact (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative (naturalPoint P') w) (.eqRefl C)).eqTrans (qmul_associative _ _ _))
  simpa only [M,y,D,P',N',x',p',A',t',w,y',i,sh,Syn.shift,GaussianRationalFubini.row_sum_body_at] using
    distance_congr read₁.eqSymm read₂.eqSymm (.eqRefl _) (.eqRefl _) mul

#print axioms from_columns
#print axioms expanded_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanSynthesis
