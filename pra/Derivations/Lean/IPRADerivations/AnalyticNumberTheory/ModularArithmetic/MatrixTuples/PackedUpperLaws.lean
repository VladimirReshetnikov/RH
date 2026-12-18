import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUpper

/-! # Covariance of the two free outputs

Left multiplication by S needs no restriction. Right multiplication
by B is covariant whenever the scalar matrices commute with B. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d B z : PTm n} {T : PTm 2}

theorem upperLeft_laws (T : PTm 2) (m d S B y z j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] candidateLaws upperLeft upperLeft T p m d m j (upperArgs p m d S B y) z := by
  refine .andI ?_ (.andI ?_ ?_)
  · unfold keeps
    ipra_enter [_hi] using [subst_candidates,subst_upperArgs,subst_inst2]
    exact (upperLeft_at _ _ _ _ _ _ _ _).eqTrans (upperLeft_at _ _ _ _ _ _ _ _).eqSymm
  · unfold affine affineAt
    ipra_enter [_ha,_hi] with [hp] using [subst_candidates,subst_upperArgs,subst_inst2,subst_add]
    ipra_rw [upperLeft_at,upperLeft_at,upperLeft_at] using [subst_add,subst_mul,subst_transpose]
    exact (mul_eq _ _ _ _ (.eqRefl _) (transpose_add_prefix _ _ _ hp (le_add_right _ _))).eqTrans
      (mul_add _ _ _ _ _ _ hp)
  unfold covariant covariantAt
  ipra_enter [_ha,_hs,_hi] with [hp] using [subst_candidates,subst_upperArgs,subst_inst2,subst_advance,subst_mul]
  ipra_rw [upperLeft_at,upperLeft_at] using [subst_mul,subst_transpose]
  exact (mul_eq _ _ _ _ (.eqRefl _) (transpose_advance _ _ _ _ _ _ hp)).eqTrans
    (mul_assoc _ _ _ _ _ _ _ hp).eqSymm

theorem upperRight_laws (m S y j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] commutesWith T p d B z) :
    Γ ⊢[PRAAx] candidateLaws upperRight upperRight T p m d m j (upperArgs p m d S B y) z := by
  refine .andI ?_ (.andI ?_ ?_)
  · unfold keeps
    ipra_enter [_hi] using [subst_candidates,subst_upperArgs,subst_inst2]
    exact (upperRight_at _ _ _ _ _ _ _ _).eqTrans (upperRight_at _ _ _ _ _ _ _ _).eqSymm
  · unfold affine affineAt
    ipra_enter [_ha,_hi] with [hp] using [subst_candidates,subst_upperArgs,subst_inst2,subst_add]
    ipra_rw [upperRight_at,upperRight_at,upperRight_at] using [subst_add,subst_mul,subst_transpose]
    exact (mul_eq _ _ _ _ (transpose_add_prefix _ _ _ hp (le_add_right _ _)) (.eqRefl _)).eqTrans
      (add_mul _ _ _ _ _ _ hp)
  unfold covariant covariantAt
  ipra_enter [ha,hs,_hi] with [hp,h] using
    [subst_candidates,subst_upperArgs,subst_inst2,subst_advance,subst_mul,subst_commutesWith]
  ipra_rw [upperRight_at,upperRight_at] using [subst_mul,subst_transpose]
  exact (mul_eq _ _ _ _ (transpose_advance _ _ _ _ _ _ hp) (.eqRefl _)).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (commutesWith_at h ha hs)).eqTrans
      (mul_assoc _ _ _ _ _ _ _ hp).eqSymm))

#print axioms upperLeft_laws
#print axioms upperRight_laws

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
