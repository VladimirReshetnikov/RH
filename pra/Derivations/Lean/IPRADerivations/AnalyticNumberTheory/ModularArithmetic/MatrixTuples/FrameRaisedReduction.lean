import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameIncidenceRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRaisedWord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedWordReduction

/-! # Reducing a sequence of lifted line representatives

Use the same normalized row test as the forward incidence count.
The larger modulus is arbitrary subject to divisibility by p.
Only the reductions of the lifted representatives enter the test. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m i x y k r : PTm n} {A U : PTm 2}

def raisingStep (Q p m i C L : PTm n) :=
  lt L (pw p m) ⋏ inst2 formBit L (formData p m i) ≐ one ⋏
    changeBase Q p m m C ≐ mul p m m m (rowShearInv p m i L)
      (residual p m one (basisColumn p m i one) (coordinateRow p m i))

def raisingSteps (A U : PTm 2) (Q p m i y x k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    raisingStep (Syn.shift Q) (Syn.shift p) (Syn.shift m) (Syn.shift i)
      (inst2 A (var 0) (Syn.shift y)) (inst2 U (var 0) (Syn.shift x)))

ipra_subst raisingStep [subst_inst2,subst_formData,subst_changeBase,subst_mul,subst_rowShearInv,
  subst_residual,subst_basisColumn,subst_coordinateRow,subst_ap2]
ipra_subst raisingSteps [Syn.subst_shift,Syn.shift_subst,subst_raisingStep,subst_inst2]

theorem raisingSteps_at (steps : Γ ⊢[PRAAx] raisingSteps A U Q p m i y x k)
    (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] raisingStep Q p m i (inst2 A r y) (inst2 U r x) := by
  ipra_elim steps at r with [hr] using [raisingSteps,subst_raisingStep,subst_inst2]

theorem raisingStep_residual {C L : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i m) (step : Γ ⊢[PRAAx] raisingStep Q p m i C L) :
    let V := basisColumn p m i one
    Γ ⊢[PRAAx] mul p one m one L V ≐ unit p one ⋏
      changeBase Q p m m C ≐ residual p m one V L := by
  ipra_obtain ⟨hl,bit,e⟩ := step
  have ok := Common.eq_of_eqb ((formBit_at p m i L).eqSymm.eqTrans bit)
  exact .andI ok (e.eqTrans (raising_residue hp hi (lt_congr (.eqRefl _) (row_size p m).eqSymm hl) ok))

theorem raisingSteps_reduce (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i m)
    (hQ : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] dvd p Q)
    (steps : Γ ⊢[PRAAx] raisingSteps A U Q p m i y x k) :
    Γ ⊢[PRAAx] residualSteps U p m one (basisColumn p m i one) x k ⋏
      changeBase Q p m m (matrixWord A Q m y k) ≐ raisedWord U p m i x k := by
  refine .andI ?_ (changeBase_word (le_trans Common.one_le_two hp) hQ h ?_)
  · unfold residualSteps
    ipra_enter [hr] with [hp,hi,steps] using [subst_raisingSteps,subst_inst2,subst_basisColumn,
      subst_mul,subst_unit]
    exact (raisingStep_residual hp hi (raisingSteps_at steps hr)).andE₁
  · unfold wordReduction
    ipra_enter [hr] with [hp,hi,steps] using [subst_raisingSteps,subst_inst2,subst_basisColumn,
      subst_residualData,subst_changeBase]
    exact (raisingStep_residual hp hi (raisingSteps_at steps hr)).andE₂.eqTrans
      (residualAt_at _ _ _ _ _ _ _).eqSymm

#print axioms raisingSteps_at
#print axioms raisingStep_residual
#print axioms raisingSteps_reduce

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
