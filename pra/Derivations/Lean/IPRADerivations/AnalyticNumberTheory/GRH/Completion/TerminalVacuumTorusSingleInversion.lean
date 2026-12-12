import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusInversion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSinglePhaseMatrix

/-! The finite vacuum inversion uses one root sample at the entire
torsion phase, with a common precision for the cofinal sum. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusSingleInversion

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFubini (columnFirst)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (qone qone_bounded bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianUniformFiniteSumBound (summandsBounded)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open SpreadFrequencyPairing (inverse)
open TerminalVacuumPhaseWord (allowance)
open TerminalVacuumTorusAverage (data)
open TerminalVacuumTorusInversion (thetaData)
open TerminalVacuumTorusPairing (frequencyBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (M A D : PTm n) := M*(M*(A*allowance D))
def replacementClock (P D A t : PTm n) := succ t+binaryLength (charge (pw P D) A D)
def phase (P D A t : PTm n) :=
  TerminalVacuumTorusInversion.phase P D A (succ t)+phasePrecisionFloor (replacementClock P D A t)

private theorem summands_from_tail (u : PTm 2) (M x A : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hA : Γ ⊢[PRAAx] le one A)
    (origin : Γ ⊢[PRAAx] inst2 u zero x ≐ qone)
    (cap : Γ ⊢[PRAAx] summandsBounded (shiftBody u) (pred M) x A one) :
    Γ ⊢[PRAAx] summandsBounded u M x A one := by
  let N := pred M
  have count : Γ ⊢[PRAAx] M ≐ succ N := Common.pos_of_one_le hM
  unfold summandsBounded at cap ⊢
  ipra_enter [hi] with [hA,count,origin,cap] using [N,PTm.subst_pred,subst_bounded,one,
    GaussianRationalReciprocal.subst_qone]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (S M) :: Γ.map Fm.shift
  have drop (a : PTm n) : Syn.subst (Syn.inst (pred i))
      (Syn.subst (Syn.up (fun k : Fin n => var k.succ)) (Syn.subst (fun k : Fin n => var k.succ) a)) = S a :=
    (congrArg (Syn.subst (Syn.inst (pred i))) (Syn.subst_up_shift (fun k : Fin n => var k.succ) a)).trans
      (Syn.subst_inst_shift (pred i) (S a))
  refine .orE (zero_or_succ i) ?_ ?_
  · exact bound_congr ((congrInst2 u Prf.hyp0 (.eqRefl (S x))).eqTrans origin.wk).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one hA.wk qone_bounded)
  · have live : (i ≐ succ (pred i)) :: Δ ⊢[PRAAx] lt (pred i) (pred (S M)) :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 count.wk hi.wk)
    have rest : (i ≐ succ (pred i)) :: Δ ⊢[PRAAx] bounded (inst2 (shiftBody u) (pred i) (S x)) (S A) one := by
      have tail := cap.wk (ψ := i ≐ succ (pred i))
      ipra_elim tail at (pred i) with [live] using [Δ,S,i,Syn.shift,drop,PTm.subst_pred,subst_bounded,one]
    rw [inst2_shiftBody] at rest
    exact bound_congr (congrInst2 u (Prf.hyp0 : (i ≐ succ (pred i)) :: Δ ⊢[PRAAx] i ≐ succ (pred i)).eqSymm
      (.eqRefl (S x))) (.eqRefl _) (.eqRefl _) rest

/-- The position-first sum with one literal phase per entry converges
to the full cardinality of the finite quotient. -/
theorem observed (B C u : PTm 2) (P D z x A t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A)
    (accept : Γ ⊢[PRAAx] inverse B C D P z)
    (origin : Γ ⊢[PRAAx] inst2 u zero (thetaData P D z x) ≐ qone)
    (cap : Γ ⊢[PRAAx] summandsBounded (shiftBody u) (pred (pw P D)) (thetaData P D z x) A one) :
    let M := pw P D
    let F := TerminalVacuumSinglePhaseMatrix.body (frequencyBody B) u
    Γ ⊢[PRAAx] distanceBounded (columnFirst F M M (data (phase P D A t) P D (thetaData P D z x)))
      (naturalPoint M) one (unit t) := by
  intro M F
  let p := phase P D A t
  let s := replacementClock P D A t
  let y := thetaData P D z x
  let b := binaryLength (charge M A D)
  have hM := pw_one_le hP D
  have tensor := TerminalVacuumTorusInversion.observed_at_clock B C u P D z x A (succ t) p
    hP accept origin cap (le_add_right _ _)
  have shift := TerminalVacuumSinglePhaseMatrix.distance (frequencyBody B) u p P D M M y A s
    hP (le_add_left _ _) (summands_from_tail u M y A hM hA origin cap)
  have paid : Γ ⊢[PRAAx] le (charge M A D*unit (succ t)) (one*unit s) := by
    have lower := mul_le_mul_right (unit (succ t)) (binary_length_correct (Γ := Γ) (charge M A D)).andE₁
    have denominator : Γ ⊢[PRAAx] unit b*unit (succ t) ≐ one*unit s :=
      (mul_comm _ _).eqTrans ((pw_add two (succ t) b).eqSymm.eqTrans (one_mul _).eqSymm)
    exact le_congr (.eqRefl _) denominator lower
  have near := distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive (succ t)) paid shift
  have full := distance_triangle_same _ _ _ _ _ _ (unit_positive (succ t))
    (distance_symmetric _ _ _ _ (unit_positive (succ t)) near) tensor
  have double : Γ ⊢[PRAAx] unit (succ t) ≐ two*unit t := by
    unfold unit
    ipra_pow_eq
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (succ t)) (unit_positive t)
    (le_congr (by ipra_ring) ((congrMul (.eqRefl one) double).eqTrans (one_mul _)).eqSymm
      (le_refl (two*unit t))) full

#print axioms observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusSingleInversion
