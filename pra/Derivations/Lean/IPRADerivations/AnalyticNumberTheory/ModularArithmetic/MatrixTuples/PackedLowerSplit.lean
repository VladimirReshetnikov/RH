import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLower

/-! # A splitting map for the next generator

The map need only annihilate each earlier generator individually.
It then annihilates all their combinations for every scalar program. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d t j w k L : PTm n} {U : PTm 2}

def killsEarlier (U : PTm 2) (p d t j w L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶
    mul (Syn.shift p) (Syn.shift d) (Syn.shift t) (Syn.shift d)
      (Syn.shift L) (inst2 U (var 0) (Syn.shift w)) ≐ zero)

def splitsNext (U : PTm 2) (p d t j w L : PTm n) :=
  killsEarlier U p d t j w L ⋏ mul p d t d L (inst2 U j w) ≐ unit p d

ipra_subst killsEarlier [Syn.shift_subst,Syn.subst_shift,subst_mul,subst_inst2]
ipra_subst splitsNext [subst_killsEarlier,subst_mul,subst_inst2,subst_unit]

theorem killsEarlier_at (h : Γ ⊢[PRAAx] killsEarlier U p d t j w L) (hk : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] mul p d t d L (inst2 U k w) ≐ zero := by
  unfold killsEarlier at h
  ipra_elim h at k with [hk] using [subst_mul,subst_inst2]

theorem kills_lower (T : PTm 2) (m i z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] killsEarlier U p d t j w L) :
    Γ ⊢[PRAAx] mul p d t d L (lower U T p m d t j i w z) ≐ zero := by
  refine mul_matrixSum_zero _ _ _ _ _ _ _ hp ?_
  ipra_enter [hk] with [hp,h] using [subst_mul,subst_lowerData,subst_inst2,subst_killsEarlier]
  refine (mul_eq _ _ _ _ (.eqRefl _) (lowerTerm_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (killsEarlier_at h hk) (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ hp))

#print axioms kills_lower

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
