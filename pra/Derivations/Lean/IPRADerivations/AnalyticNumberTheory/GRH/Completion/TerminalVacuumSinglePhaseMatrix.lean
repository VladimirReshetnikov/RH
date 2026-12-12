import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumPhaseWord

/-! The Fourier sum uses single root samples at the complete additive
frequency. The comparison with the tensor phase is funded once over
all entries, retaining the original signed theta values. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSinglePhaseMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFubini (row rowBody rowSumBody row_entry row_sum_at columnFirst)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianUniformFiniteSumBound (summandsBounded)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open TerminalVacuumPhaseWord (reference allowance subst_reference subst_allowance)
open TerminalVacuumTorusAverage (data subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (f u : PTm 2) (p P D j r x : PTm n) :=
  qmul (inst2 u j x) (reference p P D (inst2 f j x) r)

ipra_subst entry [subst_reference,subst_inst2]

def body (f u : PTm 2) : PTm 3 :=
  entry f u (fstT (fstT (var 2))) (sndT (fstT (var 2))) (fstT (sndT (var 2)))
    (var 0) (var 1) (sndT (sndT (var 2)))

theorem body_at (f u : PTm 2) (p P D j r x : PTm n) :
    Γ ⊢[PRAAx] inst3 (body f u) j r (data p P D x) ≐ entry f u p P D j r x := by
  ipra_eval [body,data,subst_entry]

theorem entry_distance (f u : PTm 2) (p P D j r x A s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (amp : Γ ⊢[PRAAx] bounded (inst2 u j x) A one) :
    Γ ⊢[PRAAx] distanceBounded (inst3 (TerminalVacuumTorusMatrix.matrix f u) j r (data p P D x))
      (inst3 (body f u) j r (data p P D x)) (A*allowance D) (unit s) := by
  have localPhase := TerminalVacuumPhaseWord.compare p P D (inst2 f j x) r s hP hp
  exact distance_congr (TerminalVacuumTorusMatrix.matrix_at f u p P D j r x).eqSymm
    (body_at f u p P D j r x).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive s) amp localPhase)

private theorem row_distance (f u : PTm 2) (p P D j M x A s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (amp : Γ ⊢[PRAAx] bounded (inst2 u j x) A one) :
    Γ ⊢[PRAAx] distanceBounded (row (TerminalVacuumTorusMatrix.matrix f u) j M (data p P D x))
      (row (body f u) j M (data p P D x)) (M*(A*allowance D)) (unit s) := by
  apply sum_distance _ _ _ _ _ _ _ (unit_positive s)
  unfold termsDistance
  ipra_enter [_index] with [hP,hp,amp] using [subst_data,subst_phasePrecisionFloor,subst_allowance,
    GaussianCoefficientNameBounds.subst_unit,subst_bounded,one]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let y := data (S p) (S P) (S D) (S x)
  let Δ := lt i (S M) :: Γ.map Fm.shift
  have left := congrInst3 (Γ := Δ) (TerminalVacuumTorusMatrix.matrix f u) (fst_pair (S j) y) (.eqRefl i)
    (snd_pair (S j) y)
  have right := congrInst3 (Γ := Δ) (body f u) (fst_pair (S j) y) (.eqRefl i) (snd_pair (S j) y)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (entry_distance f u (S p) (S P) (S D) (S j) i (S x) (S A) (S s) hP hp amp)

/-- The phase replacement costs only one paid observation error per
actual matrix cell. Both positions and frequencies keep their bounds. -/
theorem distance (f u : PTm 2) (p P D N M x A s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (amp : Γ ⊢[PRAAx] summandsBounded u N x A one) :
    Γ ⊢[PRAAx] distanceBounded (columnFirst (TerminalVacuumTorusMatrix.matrix f u) N M (data p P D x))
      (columnFirst (body f u) N M (data p P D x)) (N*(M*(A*allowance D))) (unit s) := by
  let y := data p P D x
  have left := GaussianRationalFubini.fubini (Γ := Γ) (TerminalVacuumTorusMatrix.matrix f u) N M y
  have right := GaussianRationalFubini.fubini (Γ := Γ) (body f u) N M y
  refine distance_congr left right (.eqRefl _) (.eqRefl _) ?_
  apply sum_distance _ _ _ _ _ _ _ (unit_positive s)
  unfold termsDistance
  unfold summandsBounded at amp
  ipra_enter [hi] with [hP,hp,amp] using [y,subst_data,subst_phasePrecisionFloor,subst_allowance,
    GaussianCoefficientNameBounds.subst_unit,subst_bounded,one]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (S N) :: Γ.map Fm.shift
  have drop (a : PTm n) : Syn.subst (Syn.inst i)
      (Syn.subst (Syn.up (fun k : Fin n => var k.succ)) (Syn.subst (fun k : Fin n => var k.succ) a)) = S a :=
    (congrArg (Syn.subst (Syn.inst i)) (Syn.subst_up_shift (fun k : Fin n => var k.succ) a)).trans
      (Syn.subst_inst_shift i (S a))
  have weight : Δ ⊢[PRAAx] bounded (inst2 u i (S x)) (S A) one := by
    ipra_elim amp at i with [hi] using [Δ,S,i,Syn.shift,drop,subst_bounded,one]
  rw [← GaussianRationalFubini.row_sum_body_at,← GaussianRationalFubini.row_sum_body_at]
  exact distance_congr (row_sum_at (TerminalVacuumTorusMatrix.matrix f u) i (S M) (data (S p) (S P) (S D) (S x))).eqSymm
    (row_sum_at (body f u) i (S M) (data (S p) (S P) (S D) (S x))).eqSymm (.eqRefl _) (.eqRefl _)
    (row_distance f u (S p) (S P) (S D) i (S M) (S x) (S A) (S s) hP hp weight)

#print axioms distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSinglePhaseMatrix
