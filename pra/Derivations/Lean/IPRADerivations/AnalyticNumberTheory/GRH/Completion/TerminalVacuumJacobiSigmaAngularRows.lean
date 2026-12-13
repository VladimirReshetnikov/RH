import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRelativeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve
import IPRADerivations.Core.BinderTactics

/-! Both literal angular columns of the half-period derivative use
independent phase precision. Moving the backward sign from the
frequency into its angular column gives the two relative tails. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaAngularRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open GaussianRationalMetric (qnegative bounded)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRationalFiniteSum (sum)
open TerminalVacuumJacobiGaugeCoordinates (holomorphicIndex subst_holomorphicIndex)
open TerminalVacuumJacobiGaugeSamples (rotation subst_rotation)
open TerminalVacuumJacobiIndex (mode subst_mode)
open TerminalVacuumJacobiSigmaRelativeTail (phaseBounds finite_tail)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

def rawAngle (back : Bool) (p j : PTm n) :=
  rotation p two (holomorphicIndex two Z1 Z0 (mode back two Z0 j))

def angle (back : Bool) (p j : PTm n) :=
  if back then qnegative (rawAngle back p j) else rawAngle back p j

def angularBody (back : Bool) : PTm 2 := angle back (var 1) (succ (var 0))

namespace LocalSubst
ipra_subst rawAngle [subst_holomorphicIndex,subst_rotation,subst_mode,ZT.subst_ofNat,two,one]
@[simp] theorem subst_angle {m : ℕ} (σ : Fin n → PTm m) (back : Bool) (p j : PTm n) :
    Syn.subst σ (angle back p j) = angle back (Syn.subst σ p) (Syn.subst σ j) := by
  cases back <;> simp only [angle,Bool.false_eq_true,if_false,if_true,subst_rawAngle,GaussianRationalMetric.subst_qnegative]
end LocalSubst

theorem body_at (back : Bool) (p j : PTm n) :
    inst2 (angularBody back) j p = angle back p (succ j) := by
  simp only [angularBody,inst2,LocalSubst.subst_angle,PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem angular_bound (back : Bool) (p j : PTm n) (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] bounded (angle back p j) (num 65) (num 64) := by
  have hP := order_positive (Γ := Γ) (two : PTm n) Common.one_le_two
  have raw : Γ ⊢[PRAAx] bounded (rawAngle back p j) (num 65) (num 64) :=
    root_sample_unit_reserve p _ _ hP (le_of_lt (remainder_range _ _ hP)) hp
  cases back
  · exact raw
  · exact bounded_negative _ _ _ (by ipra_le!) raw

/-- The actual sign-corrected relative derivative half-tail spends
only 8/35 of the common leading factor, at every finite cutoff. -/
theorem relative_tail (back : Bool) (p q c d K : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le (two*d) c) (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] bounded
      (sum (TerminalVacuumJacobiSigmaRelativeTail.body (angularBody back)) K
        (TerminalVacuumJacobiSigmaRelativeTail.input q c d p)) (num 8) (num 7*num 5) := by
  apply finite_tail _ _ _ _ _ _ hd hc
  unfold phaseBounds
  ipra_enter [_hi] with [hp]
  rw [body_at]
  exact angular_bound back _ _ hp

#print axioms angular_bound
#print axioms relative_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaAngularRows
