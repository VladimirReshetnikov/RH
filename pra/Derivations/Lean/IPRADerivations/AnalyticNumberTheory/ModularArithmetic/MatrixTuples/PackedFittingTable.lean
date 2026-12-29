import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProjectorTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingCertificate

/-! # Constructing the projector data from polynomial tests

For each matrix the input gives the degree and argument of a
polynomial with singular, non-nilpotent value. Its Fitting rank
and the last row of the companion projector supply the required
rank and coefficients. The dimension is passed once as a parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1290000
set_option maxRecDepth 24600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (projectorTest singularNonNilpotent subst_singularNonNilpotent fitting_projector_test
  scalarHorner subst_scalarHorner fittingRank subst_fittingRank fittingData subst_fittingData
  companionCoefficients subst_projectorTest)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p m L x i : PTm n}

def fittingInput (F G B : PTm 2) (p m x i : PTm n) :=
  let A := inst2 G i x
  let b := inst2 B i x
  integralRect p A m m ⋏
    singularNonNilpotent (scalarHorner F A m (fstT b) (sndT b) (succ (fstT b))) m

def fittingTable (F G B : PTm 2) (p m L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    fittingInput F G B (Syn.shift p) (Syn.shift m) (Syn.shift x) (var 0))

def fittingRecord (F : PTm 2) (m A b : PTm n) :=
  let e := fstT b
  let z := sndT b
  pairT (pred m) (pairT (fittingData RationalCharacteristicVariation.coefficients F m (pairT A m) e z)
    (fittingRank (scalarHorner F A m e z (succ e)) m))

def fittingRows (F G B : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  fittingRecord F (fstT (var 1)) (inst2 G (var 0) x) (inst2 B (var 0) x)

ipra_subst fittingInput [subst_integralRect,subst_singularNonNilpotent,subst_scalarHorner,
  subst_inst2,subst_fstT,subst_sndT]
ipra_subst fittingTable [Syn.shift_subst,Syn.subst_shift,subst_fittingInput]
ipra_subst fittingRecord [subst_pairT,PTm.subst_pred,subst_fittingData,subst_fittingRank,
  subst_scalarHorner,subst_fstT,subst_sndT]

theorem fittingRows_at (F G B : PTm 2) (m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (fittingRows F G B) i (pairT m x) ≐
      fittingRecord F m (inst2 G i x) (inst2 B i x) := by
  ipra_eval! [fittingRows,subst_fittingRecord,subst_inst2]

private theorem from_record {d y r A : PTm n}
    (src : Γ ⊢[PRAAx] inst2 G i x ≐ A)
    (record : Γ ⊢[PRAAx] inst2 B i x ≐ pairT d (pairT y r))
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (rank : Γ ⊢[PRAAx] le one r ⋏ lt r m)
    (test : Γ ⊢[PRAAx] projectorTest F A m d y (natCode one) (natCode r)) :
    Γ ⊢[PRAAx] projectorRow F G B p m x i := by
  dsimp only [projectorRow]
  ipra_rw [src,record] using [subst_integralRect,subst_projectorTest,subst_fstT,subst_sndT,subst_natCode]
  ipra_rw* [fst_pair,snd_pair] using [subst_projectorTest,subst_fstT,subst_sndT,subst_natCode]
  exact .andI ia (.andI rank.andE₁ (.andI rank.andE₂ test))

theorem fittingInput.projector (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] fittingInput F G B p m x i) :
    Γ ⊢[PRAAx] projectorRow companionCoefficients (originalMatrices G) (fittingRows F G B)
      p m (pairT m x) i := by
  exact from_record (originalMatrices_at G i m x) (fittingRows_at F G B m x i)
    h.andE₁ (singularNonNilpotent.bounds hm h.andE₂)
    (fitting_projector_test F (inst2 G i x) (fstT (inst2 B i x)) (sndT (inst2 B i x)) hm)

theorem fittingTable.projectors (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] fittingTable F G B p m L x) :
    Γ ⊢[PRAAx] projectorTable companionCoefficients (originalMatrices G) (fittingRows F G B)
      p m L (pairT m x) := by
  unfold projectorTable
  ipra_enter [hi] with [hm] using [subst_projectorRow,subst_pairT]
  exact fittingInput.projector hm (h.allOpen.wk.impE hi)

#print axioms fittingRows_at
#print axioms fittingInput.projector
#print axioms fittingTable.projectors

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
