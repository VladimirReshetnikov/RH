import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenCofinal

/-! Read the eleven-unit scalar bound at one packed datum. The transfer
to a fixed source uses twice its order on the moving source. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingScalar

open_ipra
open NearRowsCofinal (cutoffCoordinate movingNeg movingPos movingPower movingSource)
open NearRowsNodes (nearPower subst_nearPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open ScalarElevenCofinal (moving_power_at11 scalarAtCutoff11)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moving (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (k x : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x))
    (scalar : Γ ⊢[PRAAx] (scalarAtCutoff11 s t M).subst (fun _ => pairT k x)) :
    Γ ⊢[PRAAx] movingPower s t k x := by
  let H := G ⋏ scalarAtCutoff11 s t M
  have both : [H] ⊢[PRAAx] G ⋏ scalarAtCutoff11 s t M := Prf.hyp0
  have weaken {A : Fm PTm 1} (h : [G] ⊢[PRAAx] A) : [H] ⊢[PRAAx] A :=
    (Prf.impI h).ofNil.impE both.andE₁
  exact moving_power_at11 s t M H (weaken srcF) (weaken srcG) (weaken large) (weaken hM)
    both.andE₂ k x (.andI guard scalar)

def order (t : PTm 1) : PTm 1 := scalarAt (two*t) (sndT (var 0))

theorem double (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s (order t)) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (k x : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x))
    (scalar : Γ ⊢[PRAAx] (scalarAtCutoff11 s (order t) M).subst (fun _ => pairT k x)) :
    Γ ⊢[PRAAx] nearPower (movingSource s (order t)) k (two*scalarAt t x) (pairT k x)
      (scalarAt (movingNeg s (order t)) (pairT k x)) (scalarAt (movingPos s (order t)) (pairT k x)) := by
  have row := moving s (order t) M G srcF srcG large hM k x guard scalar
  have e : Γ ⊢[PRAAx] scalarAt (order t) (pairT k x) ≐ two*scalarAt t x := by
    simp only [order,scalarAt,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
    exact congrMul (.eqRefl two) (at_cutoff_field t k x)
  unfold movingPower at row
  ipra_rw [e] at row using [subst_nearPower]
  exact row

#print axioms double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingScalar
