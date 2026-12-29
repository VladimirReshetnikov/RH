import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRaisedReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRaisingLift

/-! # Raising paths from normalized row data alone

The program evaluates each row separately and constructs its matrix
at the larger modulus. The only path test is the row condition used
in the forward incidence sum. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m i x k r : PTm n} {U : PTm 2}

def formSteps (U : PTm 2) (p m i x k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    lt (inst2 U (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift m)) ⋏
    inst2 formBit (inst2 U (var 0) (Syn.shift x))
      (formData (Syn.shift p) (Syn.shift m) (Syn.shift i)) ≐ one)

def liftedPathData (Q p m i x : PTm n) := args Q p m i x

def liftAt (U : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  raisingLift (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b) (inst2 U (var 0) (sndT b))

def liftedPath (U : PTm 2) (Q p m i x k : PTm n) :=
  matrixWord (liftAt U) Q m (liftedPathData Q p m i x) k

ipra_subst formSteps [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_formData,subst_ap2]
ipra_subst liftedPathData [subst_args]
ipra_subst liftedPath [subst_matrixWord,subst_liftedPathData]

theorem formSteps_at (steps : Γ ⊢[PRAAx] formSteps U p m i x k) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] lt (inst2 U r x) (pw p m) ⋏ inst2 formBit (inst2 U r x) (formData p m i) ≐ one := by
  ipra_elim steps at r with [hr] using [formSteps,subst_inst2,subst_formData,subst_ap2]

theorem liftAt_at (U : PTm 2) (Q p m i x r : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftAt U) r (liftedPathData Q p m i x) ≐ raisingLift Q p m i (inst2 U r x) := by
  ipra_eval! [liftAt,liftedPathData,args,subst_raisingLift,subst_inst2]

theorem formSteps_lift (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (steps : Γ ⊢[PRAAx] formSteps U p m i x k) :
    Γ ⊢[PRAAx] raisingSteps (liftAt U) U Q p m i (liftedPathData Q p m i x) x k := by
  unfold raisingSteps
  ipra_enter [hr] with [hp,hQ,div,steps] using [subst_formSteps,subst_raisingStep,subst_liftedPathData,
    subst_inst2,dvd]
  ipra_scope r sh Δ
  have row := formSteps_at steps hr
  have e := liftAt_at (Γ := Δ) U (sh Q) (sh p) (sh m) (sh i) (sh x) r
  have red := changeBase_raisingLift (sh i) hp hQ div row.andE₁
  exact .andI row.andE₁ (.andI row.andE₂ ((changeBase_eq (sh Q) (sh p) (sh m) (sh m) e).eqTrans red))

theorem liftedPath_reduce (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i m)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (steps : Γ ⊢[PRAAx] formSteps U p m i x k) :
    Γ ⊢[PRAAx] changeBase Q p m m (liftedPath U Q p m i x k) ≐ raisedWord U p m i x k :=
  (raisingSteps_reduce hp hi (le_trans Common.one_le_two hQ) div
    (formSteps_lift hp hQ div steps)).andE₂

#print axioms formSteps_at
#print axioms liftAt_at
#print axioms formSteps_lift
#print axioms liftedPath_reduce

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
