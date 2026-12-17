import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCyclicPrograms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseWeightedMoves

/-! # Change the sample by addition modulo its length

On a nonzero weight it suffices to compare the weight and phase
columns with the forward translate. Neither the inverse comparison
nor any inequality on the displacement is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCyclicShift (advance subst_advance forward backward forward_at program_step)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixFamilies (weightAt subst_weightAt weightLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W G X Y T i L A : PTm 2} {N k b h m z x u j a : PTm n}

def constantOnShift (W : PTm 2) (N k z a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let w := fun r => weightAt W (Syn.shift k) r (Syn.shift z)
    neg (rationalEq (w (var 0)) scalarZero) ⟶
    rationalEq (w (advance (Syn.shift N) (Syn.shift a) (var 0))) (w (var 0)))

ipra_subst constantOnShift [Syn.subst_shift,Syn.shift_subst,neg,subst_weightAt,subst_rationalEq,
  subst_scalarZero,subst_advance]

theorem cyclic_weights (size : Γ ⊢[PRAAx] inst2 L zero u ≐ N)
    (step : Γ ⊢[PRAAx] inst2 A zero u ≐ a)
    (h : Γ ⊢[PRAAx] constantOnShift W N k z a) :
    Γ ⊢[PRAAx] weightLaw W (forward L A) (backward L A) N k z u := by
  have rows := h.allOpen
  unfold weightLaw
  ipra_enter [hj,nz] with [size,step] using [neg,subst_weightAt,subst_inst2,subst_rationalEq,subst_scalarZero]
  have move := program_step A size hj
  refine .andI move.andE₁ (.andI ?_ move.andE₂)
  rw [forward_at]
  ipra_rw [size,step] using [subst_rationalEq,subst_weightAt,subst_advance]
  exact (rows.wk.wk.impE hj).impE nz

theorem moves_of_cyclic (size : Γ ⊢[PRAAx] inst2 L zero u ≐ N)
    (step : Γ ⊢[PRAAx] inst2 A zero u ≐ a)
    (weights : Γ ⊢[PRAAx] constantOnShift W N k z a)
    (phases : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (rationalEq (weightAt W (Syn.shift k) (var 0) (Syn.shift z)) scalarZero) ⟶
      phaseMove G X Y T i (forward L A) (Syn.shift b) (Syn.shift h) (Syn.shift m)
        (Syn.shift x) (Syn.shift u) (var 0))) :
    Γ ⊢[PRAAx] movesOnSupport W G X Y T i (forward L A) (backward L A) N k b h m z x u :=
  .andI (cyclic_weights size step weights) phases

#print axioms cyclic_weights
#print axioms moves_of_cyclic

end LeanProofs.IPRA.Analysis.RationalNegacyclic
