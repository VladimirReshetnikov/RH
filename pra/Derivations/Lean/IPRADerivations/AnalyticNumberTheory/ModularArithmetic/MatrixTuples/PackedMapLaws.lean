import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerPrograms
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUpperLaws

/-! # Coset comparisons for the concrete intertwining programs

At candidate i the equation is S F + X V = F B. All conditions
on this equation follow from the scalar action and a single map
splitting the next generator modulo the preceding generators. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d t j B w z r : PTm n} {U T D R : PTm 2}

theorem lowerMap_laws (U : PTm 2) (m t S B w j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) :
    Γ ⊢[PRAAx] candidateLaws (lowerMap U T) (nextMap U T) T p m d t j (mapData p m d t S B w z) z := by
  refine .andI ?_ (.andI ?_ ?_)
  · unfold keeps
    ipra_enter [hi] with [hp,h] using [subst_candidates,subst_mapData,subst_inst2,subst_scalarRows]
    exact (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((lower_keeps _ _ _ hp h hi).eqTrans (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  · unfold affine affineAt
    ipra_enter [_ha,_hi] with [hp,h] using
      [subst_candidates,subst_mapData,subst_inst2,subst_add,subst_scalarRows]
    exact (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((lower_add _ _ _ _ _ _ _ hp h).eqTrans
        (add_eq _ _ _ (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
          (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm))
  unfold covariant covariantAt
  ipra_enter [_ha,hs,_hi] with [hp,h] using
    [subst_candidates,subst_mapData,subst_inst2,subst_advance,subst_mul,subst_scalarRows]
  exact (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((lower_advance _ _ _ _ _ _ hp h hs).eqTrans
      (mul_eq _ _ _ _ (nextMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)))

theorem lowerMap_killed (T : PTm 2) (m S B z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] killsEarlier U p d t j w (inst2 R j r)) :
    Γ ⊢[PRAAx] annihilates (lowerMap U T) R p m d t (pw p d) j (mapData p m d t S B w z) r := by
  unfold annihilates
  ipra_enter [_hi] with [hp,h] using
    [subst_killsEarlier,subst_mapData,subst_mul,subst_inst2,subst_size]
  exact (mul_eq _ _ _ _ (.eqRefl _) (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans
    (kills_lower _ _ _ _ hp h)

theorem map_step (m S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) (hu : Γ ⊢[PRAAx] rightUnits T D p d z)
    (hc : Γ ⊢[PRAAx] commutesWith T p d B z)
    (hr : Γ ⊢[PRAAx] splitsNext U p d t j w (inst2 R j r)) :
    Γ ⊢[PRAAx] cosetStep upperLeft (lowerMap U T) (nextMap U T) upperRight R
      (scaling T) (scaling D) subtract restore p m d t (pw p d) j
      (mapData p m d t S B w z) r (scaleArgs p m d z) (shape p m d) := by
  have h₁ := le_trans Common.one_le_two hp
  exact cosetStep_of_maps hp hu (upperLeft_laws _ _ _ _ _ _ _ _ h₁)
    (lowerMap_laws _ _ _ _ _ _ _ h₁ h) (upperRight_laws _ _ _ _ h₁ hc)
    (upperRight_bounded _ _ _ _ _ _ h₁) (lowerMap_killed _ _ _ _ _ h₁ hr.andE₁)
    hr.andE₂ (nextMap_offset _ _ _ _ _ _ _ _ _ _ _)

#print axioms map_step

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
