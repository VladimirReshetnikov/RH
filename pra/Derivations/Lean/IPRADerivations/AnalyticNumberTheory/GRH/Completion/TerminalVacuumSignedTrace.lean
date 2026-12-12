import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTracePhase
import IPRADerivations.DiophantineNumberTheory.SignedEuclidean

/-! The Fourier inversion uses the commutator of the *negative*
lattice shift with the position. Reduce a signed trace table with this
orientation and verify its contraction modulo the conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq rem_mul_right_congr rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (quotient remainder euclidean subst_remainder)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadFrequencyPairing (dot subst_dot)
open TerminalVacuumTorusPairing (digitBody frequencyBody)
open TerminalVacuumTracePhase (contraction body_at subst_contraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceEntry (T : ZT 2) (i j z : PTm n) : ZT n :=
  ⟨inst2 T.pos i (pairT j z),inst2 T.neg i (pairT j z)⟩

def negativeColumns (T : ZT 2) : PTm 2 :=
  remainder (-traceEntry T (var 0) (fstT (var 1)) (sndT (sndT (var 1)))) (fstT (sndT (var 1)))

def negativeTrace (T : ZT 2) (P D z j r : PTm n) : ZT n :=
  ⟨contraction T.neg P D z j r,contraction T.pos P D z j r⟩

ipra_subst traceEntry [ZT.subst]
ipra_subst negativeTrace [ZT.subst,subst_contraction]

/-- Signed Euclidean reconstruction provides the modular balance
that replaces a signed coefficient by a natural phase exponent. -/
private theorem residue_balance (v : ZT n) (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rem (remainder v P+v.neg) P ≐ rem v.pos P := by
  let q := quotient v P
  refine rem_eq_of_eq (Common.pos_of_one_le hP) (k₁ := q.pos) (k₂ := q.neg) ?_
  have eq := ZT.toZ_eq (euclidean v P hP).andE₁
  apply deriveNat
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat] at eq
  unfold ZT.toZ at eq
  ipra_simps
  linear_combination -eq

private theorem negative_at (T : ZT 2) (P i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (negativeColumns T) i (pairT j (pairT P z)) ≐ remainder (-traceEntry T i j z) P := by
  simp only [negativeColumns,inst2,subst_remainder,ZT.subst_neg,subst_traceEntry,subst_fstT,
    subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have fields := snd_pair (Γ := Γ) j (pairT P z)
  ipra_congr (remainder (-traceEntry T (var 0) (var 1) (var 2)) (var 3) : PTm 4)
    with [.eqRefl i,fst_pair j (pairT P z),(congrSnd fields).eqTrans (snd_pair P z),
      (congrFst fields).eqTrans (fst_pair P z)] using [subst_remainder,ZT.subst_neg,subst_traceEntry]

private theorem column_balance (T : ZT 2) (P D z j i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) :
    let y := pairT P j
    Γ ⊢[PRAAx] rem (dot digitBody (negativeColumns T) D y (pairT i (pairT P z))+
      dot digitBody T.pos D y (pairT i z)) P ≐ rem (dot digitBody T.neg D y (pairT i z)) P := by
  intro y
  unfold dot
  refine Prf.eqSymm (rem_sum_add _ _ _ P D _ _ _ hP ?_)
  ipra_enter [_hk] with [hP] using [y,rem]
  let S (v : PTm n) := Syn.shift v
  let k : PTm (n+1) := var 0
  let b := pairT (S P) (S j)
  let row := pairT (S i) (S z)
  let row' := pairT (S i) (pairT (S P) (S z))
  let m := inst2 digitBody k b
  let t := traceEntry T k (S i) (S z)
  let v := remainder (-t) (S P)
  let Δ := lt k (S D) :: Γ.map Fm.shift
  have hneg := (SpreadFrequencyPairing.body_at (Γ := Δ) digitBody (negativeColumns T) k b row').eqTrans
    (congrMul (.eqRefl m) (negative_at T (S P) k (S i) (S z)))
  have hpos := SpreadFrequencyPairing.body_at (Γ := Δ) digitBody T.pos k b row
  have hminus := SpreadFrequencyPairing.body_at (Γ := Δ) digitBody T.neg k b row
  have shape : Δ ⊢[PRAAx] m*v+m*t.pos ≐ (v+t.pos)*m := by ipra_ring
  apply Prf.eqSymm
  refine (congrAp2 remF ((congrAdd hneg hpos).eqTrans shape) (.eqRefl _)).eqTrans ?_
  exact (rem_mul_right_congr m (Common.pos_of_one_le hP) (residue_balance (-t) (S P) hP)).eqTrans
    (congrAp2 remF ((mul_comm t.neg m).eqTrans hminus.eqSymm) (.eqRefl _))

private theorem trace_balance (T : ZT 2) (P D z j r : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rem (contraction (negativeColumns T) P D (pairT P z) j r+
      contraction T.pos P D z j r) P ≐ rem (contraction T.neg P D z j r) P := by
  unfold contraction
  refine Prf.eqSymm (rem_sum_add _ _ _ P D _ _ _ hP ?_)
  ipra_enter [_hi] with [hP] using [TerminalVacuumTracePhase.subst_data,rem]
  let S (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let B := negativeColumns T
  let Δ := lt i (S D) :: Γ.map Fm.shift
  have first := body_at (Γ := Δ) B (S P) (S D) (pairT (S P) (S z)) (S j) (S r) i
  have positive := body_at (Γ := Δ) T.pos (S P) (S D) (S z) (S j) (S r) i
  have negative := body_at (Γ := Δ) T.neg (S P) (S D) (S z) (S j) (S r) i
  apply Prf.eqSymm
  refine (congrAp2 remF (congrAdd first positive) (.eqRefl _)).eqTrans ?_
  unfold TerminalVacuumTracePhase.term
  refine (congrAp2 remF (add_mul _ _ _).eqSymm (.eqRefl _)).eqTrans ?_
  refine (rem_mul_right_congr (digit (S P) (S r) i) (Common.pos_of_one_le hP)
    (column_balance T (S P) (S D) (S z) (S j) i hP)).eqTrans ?_
  exact congrAp2 remF negative.eqSymm (.eqRefl _)

/-- Reducing each negative basis pairing and then contracting gives
the signed remainder of the full negative trace. -/
theorem trace_residue (T : ZT 2) (P D z j r : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rem (contraction (negativeColumns T) P D (pairT P z) j r) P ≐
      remainder (negativeTrace T P D z j r) P := by
  let value := negativeTrace T P D z j r
  let index := remainder value P
  have eq := (trace_balance T P D z j r hP).eqTrans (residue_balance value P hP).eqSymm
  have small := (euclidean value P hP).andE₂
  let hp := Common.pos_of_one_le hP
  have congr := rem_of_balanced_add (a := contraction T.pos P D z j r) (c := contraction T.pos P D z j r)
    hp (.eqRefl _) (.eqRefl _) (.eqRefl _) eq
  exact congr.eqTrans (Division.div_mod_of_lt (x := index) hp small).andE₂

/-- The single-root phase of the original cell uses the signed trace
of the negative shift, at the same sampled precision. -/
theorem sample_at (T : ZT 2) (u : PTm 2) (p P D x z j r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) :
    let B := negativeColumns T
    let y := TerminalVacuumTorusPairing.data P D (pairT P z) x
    Γ ⊢[PRAAx] inst3 (TerminalVacuumSinglePhaseMatrix.body (frequencyBody B) u) j r
        (TerminalVacuumTorusAverage.data p P D y) ≐
      qmul (inst2 u j y) (rootSample p P (remainder (negativeTrace T P D z j r) P)) := by
  intro B y
  refine (TerminalVacuumTracePhase.sample_at B u p P D (pairT P z) x j r).eqTrans ?_
  apply qmul_congr (.eqRefl _)
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,trace_residue T P D z j r hP] using [subst_rootSample]

#print axioms trace_residue
#print axioms sample_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedTrace
