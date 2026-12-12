import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicCompactTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicComputedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPrimitiveNodes

/-! Compare the actual Horner values on the primitive node list with
a finite coefficient fold of exact arithmetic Ramanujan traces. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicHornerTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalFubini (row column rowFirst columnFirst row_entry column_entry)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes subst_nodes generator_at)
open TerminalVacuumCyclotomicEvaluation (coeffBody coefficient_at evaluate_distance)
open TerminalVacuumCyclotomicCompactTrace (powerTrace subst_powerTrace compactTerm subst_compactTerm compact_at)
open TerminalVacuumRamanujanTrace (part subst_part)
open TerminalVacuumRamanujanSchedule (phase subst_phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (C N p P : PTm n) := pairT (pairT C N) (pairT p P)
def hornerTerm (C p P i : PTm n) := evaluate C (entry (nodes p P) i)
def hornerBody : PTm 2 := hornerTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def sampled (C p P : PTm n) := sum hornerBody (phi P) (pairT C (pairT p P))
def arithmetic (P i : PTm n) := qsub (naturalPoint (part true P i)) (naturalPoint (part false P i))
def exactTerm (C N P i : PTm n) := qmul (coefficient C N i) (arithmetic P i)
def exactBody : PTm 2 := exactTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def exactTrace (C N P : PTm n) := sum exactBody (succ N) (pairT C (pairT N P))

def matrixTerm (C N p P r i : PTm n) := qmul (coefficient C N i) (compactTerm p P i r)
def matrix : PTm 3 :=
  let left := fstT (var 2)
  let right := sndT (var 2)
  matrixTerm (fstT left) (sndT left) (fstT right) (sndT right) (var 0) (var 1)

ipra_subst data
ipra_subst hornerTerm [GaussianRationalHorner.subst_evaluate,subst_entry,subst_nodes]
ipra_subst arithmetic [GaussianRationalMetric.subst_qsub,subst_naturalPoint,subst_part]
ipra_subst exactTerm [GaussianRationalHorner.subst_qmul,subst_coefficient,subst_arithmetic]
ipra_subst matrixTerm [GaussianRationalHorner.subst_qmul,subst_coefficient,subst_compactTerm]

theorem horner_at (C p P r : PTm n) :
    Γ ⊢[PRAAx] inst2 hornerBody r (pairT C (pairT p P)) ≐ hornerTerm C p P r := by
  simp only [hornerBody,inst2,subst_hornerTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have inner := snd_pair (Γ := Γ) C (pairT p P)
  ipra_congr (hornerTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst inner).eqTrans (fst_pair p P),(congrSnd inner).eqTrans (snd_pair p P),.eqRefl r]
    using [subst_hornerTerm]

private theorem exact_at (C N P i : PTm n) :
    Γ ⊢[PRAAx] inst2 exactBody i (pairT C (pairT N P)) ≐ exactTerm C N P i := by
  simp only [exactBody,inst2,subst_exactTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have inner := snd_pair (Γ := Γ) C (pairT N P)
  ipra_congr (exactTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst inner).eqTrans (fst_pair N P),(congrSnd inner).eqTrans (snd_pair N P),.eqRefl i]
    using [subst_exactTerm]

private theorem matrix_at (C N p P r i : PTm n) :
    Γ ⊢[PRAAx] inst3 matrix r i (data C N p P) ≐ matrixTerm C N p P r i := by
  simp only [matrix,inst3,subst_matrixTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  unfold data
  have left := fst_pair (Γ := Γ) (pairT C N) (pairT p P)
  have right := snd_pair (Γ := Γ) (pairT C N) (pairT p P)
  ipra_congr (matrixTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst left).eqTrans (fst_pair C N),(congrSnd left).eqTrans (snd_pair C N),
      (congrFst right).eqTrans (fst_pair p P),(congrSnd right).eqTrans (snd_pair p P),.eqRefl r,.eqRefl i]
    using [subst_matrixTerm]

private theorem phase_power (p P i r : PTm n) :
    Γ ⊢[PRAAx] TerminalVacuumCyclotomicPowers.observed p P (label P r) i ≐ compactTerm p P i r := by
  unfold TerminalVacuumCyclotomicPowers.observed compactTerm TerminalVacuumCyclotomicCompactTrace.powerSample
  ipra_congr (CharacterRootObservation.rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,congrAp2 remF (mul_comm (label P r) i) (.eqRefl P)]
    using [CharacterRootObservation.subst_rootSample]

private theorem row_value (C N p P r : PTm n) :
    Γ ⊢[PRAAx] row matrix r (succ N) (data C N p P) ≐
      TerminalVacuumCyclotomicEvaluation.observed C N p P (label P r) := by
  ipra_qsum_congr [_hi] using [row,subst_data,TerminalVacuumCyclotomicEvaluation.observed,
    TerminalVacuumCyclotomicEvaluation.subst_data,subst_label]
  ipra_scope i sh Δ
  exact (matrix_at (sh C) (sh N) (sh p) (sh P) (sh r) i).eqTrans
    ((qmul_congr (.eqRefl _) (phase_power (sh p) (sh P) i (sh r)).eqSymm).eqTrans
      (TerminalVacuumCyclotomicEvaluation.body_at (sh C) (sh N) (sh p) (sh P) (label (sh P) (sh r)) i).eqSymm)

private theorem column_value (C N p P i : PTm n) :
    Γ ⊢[PRAAx] column matrix i (phi P) (data C N p P) ≐ qmul (coefficient C N i) (powerTrace p P i) := by
  ipra_qsum_congr [_hr] using [column,powerTrace,subst_data,TerminalVacuumRamanujanMobius.subst_data,
    phi,subst_ap2,subst_coefficient]
  ipra_scope r sh Δ
  exact (matrix_at (sh C) (sh N) (sh p) (sh P) r (sh i)).eqTrans
    (qmul_congr (.eqRefl _) (compact_at (sh p) (sh P) (sh i) r).eqSymm)

/-- Read the exact coefficient trace from the native phase matrix, with one
Ramanujan approximation error per original polynomial coefficient. -/
theorem coefficient_trace (C N p P A t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (phase P t) p)
    (caps : Γ ⊢[PRAAx] summandsBounded coeffBody (succ N) (pairT C N) A one) :
    Γ ⊢[PRAAx] distanceBounded (columnFirst matrix (phi P) (succ N) (data C N p P))
      (exactTrace C N P) (succ N*A) (unit t) := by
  ipra_qsum_dist A (unit t) [hi] with [hP,late,caps] using
    [columnFirst,exactTrace,subst_data,phi,subst_ap2,subst_phase,subst_summandsBounded,subst_unit,one]
  ipra_scope i sh Δ
  let C' := sh C
  let N' := sh N
  let p' := sh p
  let P' := sh P
  let A' := sh A
  let t' := sh t
  have read := column_value (Γ := Δ) C' N' p' P' i
  have power := TerminalVacuumCyclotomicCompactTrace.power_trace_eq p' P' i hP
  have signedTrace := TerminalVacuumRamanujanTrace.observed_at p' P' i t' hP late
  have err := distance_congr power.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) signedTrace
  have weight := GaussianRationalReciprocal.bound_congr (coefficient_at C' N' i) (.eqRefl _) (.eqRefl _)
    (summand_bound_at coeffBody (succ N') (pairT C' N') A' one i caps hi)
  exact distance_congr read.eqSymm (exact_at C' N' P' i).eqSymm (Common.mul_one_right A') (.eqRefl _)
    (distance_mul_left_one (unit_positive t') weight err)

/-- The original Horner sum over the stored primitive nodes is cofinally
close to an exact rational fold of the signed Ramanujan power traces. -/
theorem sampled_trace (C N p P A t : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hP : Γ ⊢[PRAAx] le one P)
    (powers : Γ ⊢[PRAAx] le (TerminalVacuumCyclotomicPowers.clock N t) p)
    (traces : Γ ⊢[PRAAx] le (phase P t) p)
    (caps : Γ ⊢[PRAAx] summandsBounded coeffBody (succ N) (pairT C N) A one) :
    Γ ⊢[PRAAx] distanceBounded (sampled C p P) (exactTrace C N P)
      (phi P*(succ N*A)+(succ N*A)) (unit t) := by
  have toRows : Γ ⊢[PRAAx] distanceBounded (sampled C p P) (rowFirst matrix (phi P) (succ N) (data C N p P))
      (phi P*(succ N*A)) (unit t) := by
    ipra_qsum_dist (succ N*A) (unit t) [hr] with [hlen,hP,powers,caps] using
      [sampled,rowFirst,subst_data,phi,subst_ap2,subst_unit,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
        TerminalVacuumCyclotomicPowers.subst_clock,subst_summandsBounded,one]
    ipra_scope r sh Δ
    let C' := sh C
    let N' := sh N
    let p' := sh p
    let P' := sh P
    have evalEq : Δ ⊢[PRAAx] hornerTerm C' p' P' r ≐ evaluate C' (TerminalVacuumCyclotomicPowers.generator p' P' (label P' r)) := by
      unfold hornerTerm
      ipra_congr (evaluate (var 0) (var 1) : PTm 2)
        with [.eqRefl C',generator_at p' P' r hP hr] using [GaussianRationalHorner.subst_evaluate]
    have left := (horner_at (Γ := Δ) C' p' P' r).eqTrans evalEq
    have right := row_value (Γ := Δ) C' N' p' P' r
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (evaluate_distance C' N' p' P' (label P' r) (sh A) (sh t) hlen hP powers caps)
  have toCols := GaussianRationalFubini.fubini (Γ := Γ) matrix (phi P) (succ N) (data C N p P)
  have fromRows := distance_congr toCols.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (coefficient_trace C N p P A t hP traces caps)
  exact GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ (unit_positive t) toRows fromRows

#print axioms sampled_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicHornerTrace
