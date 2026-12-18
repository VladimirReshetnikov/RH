import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMapInitial
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMapLaws

/-! # All lift stages from the scalar system and splitting maps -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t S B b K j w z r : PTm n} {U T D R : PTm 2}

def scalarSystem (T D : PTm 2) (p d B z : PTm n) :=
  scalarRows T p d z ⋏ rightUnits T D p d z ⋏ commutesWith T p d B z

def splitMaps (U R : PTm 2) (p d t K w r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    splitsNext U (Syn.shift p) (Syn.shift d) (Syn.shift t) (var 0)
      (Syn.shift w) (inst2 R (var 0) (Syn.shift r)))

ipra_subst scalarSystem [subst_scalarRows,subst_rightUnits,subst_commutesWith]
ipra_subst splitMaps [Syn.shift_subst,Syn.subst_shift,subst_splitsNext,subst_inst2]

theorem splitMaps_at (h : Γ ⊢[PRAAx] splitMaps U R p d t K w r)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] splitsNext U p d t j w (inst2 R j r) := by
  unfold splitMaps at h
  ipra_elim h at j with [hj] using [subst_splitsNext,subst_inst2]

theorem map_steps (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] scalarSystem T D p d B z)
    (hs : Γ ⊢[PRAAx] homCount p m d S B ≐ pw (pw p d) b)
    (hr : Γ ⊢[PRAAx] splitMaps U R p d t K w r) :
    Γ ⊢[PRAAx] cosetSteps upperLeft (lowerMap U T) (nextMap U T) upperRight R
      (scaling T) (scaling D) subtract restore p m d t (pw p d) b K
      (mapData p m d t S B w z) r (scaleArgs p m d z) (shape p m d) := by
  refine .andI (map_initial _ _ _ _ _ (le_trans Common.one_le_two hp) hs) ?_
  ipra_enter [hj] with [hp,h,hr] using
    [subst_cosetStep,subst_mapData,subst_scaleArgs,subst_shape,subst_scalarSystem,subst_splitMaps]
  exact map_step _ _ hp h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ (splitMaps_at hr hj)

#print axioms map_steps

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
