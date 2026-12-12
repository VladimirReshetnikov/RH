import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutSlots

/-! Compute the rational phase on the support and extend it by
zero to the whole group. Both branches use the reverse index
of the original matrix, with the level parameter reserved. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut subst_cut cut_before cut_after)
open SpreadClassMass (unitPhase subst_unitPhase)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extension (D : PTm 3) (E : PTm 2) : PTm 2 :=
  let w := sndT (var 1)
  let x := sndT w
  let p := fstT (fstT x)
  let m := sndT (fstT x)
  let i := inst2 (reverseIndex D E) (var 0) w
  cut i (pw p m) (unitPhase p zero (inst2 (formCode D) i x)) qzero

theorem extension_at (D : PTm 3) (E : PTm 2) (p N s m B z d g : PTm n) :
    let w := layoutData p N s m B z
    let i := inst2 (reverseIndex D E) g w
    Γ ⊢[PRAAx] inst2 (extension D E) g (pairT d w) ≐
      cut i (pw p m) (unitPhase p zero (inst2 (formCode D) i (payload p N s m B z))) qzero := by
  intro w i
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT d w] (extension D E) ≐ _
  simp only [extension,subst_cut,subst_unitPhase,subst_qzero,subst_inst2,subst_sndT,
    subst_fstT,pw,subst_ap2,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold i w layoutData data payload radixData
  ipra_pair_simp using [subst_cut,subst_unitPhase,subst_inst2]

theorem extension_off (D : PTm 3) (E : PTm 2) (p N s m B z d : PTm n) :
    let w := layoutData p N s m B z
    Γ ⊢[PRAAx] vanishesOff (extension D E) (reverseIndex D E) (pw p m) (survivors p N s) w
      (pairT d w) := by
  intro w
  unfold vanishesOff w
  ipra_enter [hg,ho] using [subst_layoutData,subst_survivors,subst_qzero]
  exact (extension_at _ _ _ _ _ _ _ _ _ _).eqTrans (cut_after _ _ ho)

theorem extension_on (D : PTm 3) (E : PTm 2) (p N s m B z d i : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (t : Γ ⊢[PRAAx] triangular D N s m z)
    (h : Γ ⊢[PRAAx] addresses D E N s m z) (hi : Γ ⊢[PRAAx] lt i (pw p m)) :
    let w := layoutData p N s m B z
    let g := inst2 (indices (matrixCode D)) i w
    Γ ⊢[PRAAx] inst2 (extension D E) g (pairT d w) ≐
      unitPhase p zero (inst2 (formCode D) i (payload p N s m B z)) := by
  intro w g
  have e := (group_lookup D E p N s m B z i f t h hi).andE₂
  refine (extension_at D E p N s m B z d g).eqTrans ?_
  ipra_rw [e] using [subst_cut,subst_unitPhase,subst_inst2]
  exact cut_before _ _ hi

#print axioms extension_off
#print axioms extension_on

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
