import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameChoices
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerIntertwine

/-! # Nonvanishing of every power through a subspace or a quotient

An invertible action on either end of a nonzero intertwiner rules
out nilpotence on the other end. One-sided inverses suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t V A B R : PTm n}

theorem matrixPower_ne_zero_of_subspace (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m t)) (nz : Γ ⊢[PRAAx] neg (V ≐ zero))
    (act : Γ ⊢[PRAAx] mul p m m t A V ≐ mul p m t t V B)
    (inv : Γ ⊢[PRAAx] mul p t t t B R ≐ unit p t) :
    Γ ⊢[PRAAx] neg (matrixPower p m A k ≐ zero) := by
  have e := matrixPower_intertwine k hp hv act
  have u := matrixPower_cancel k hp inv
  ipra_enter [z] with [hp,hv,nz,e,u]
  have h := le_trans Common.one_le_two hp
  apply nz.impE
  exact ipra_chain [← mul_unit hp hv, ← mul_eq _ _ _ _ (.eqRefl _) u,
    ← mul_assoc _ _ _ _ _ _ _ h, ← mul_eq _ _ _ _ e (.eqRefl _),
    mul_eq _ _ _ _ (mul_eq _ _ _ _ z (.eqRefl _)) (.eqRefl _),
    mul_eq _ _ _ _ (zero_mul_matrix _ _ _ _ h) (.eqRefl _), zero_mul_matrix _ _ _ _ h]

theorem matrixPower_ne_zero_of_quotient (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p t m)) (nz : Γ ⊢[PRAAx] neg (V ≐ zero))
    (act : Γ ⊢[PRAAx] mul p t m m V A ≐ mul p t t m B V)
    (inv : Γ ⊢[PRAAx] mul p t t t R B ≐ unit p t) :
    Γ ⊢[PRAAx] neg (matrixPower p m A k ≐ zero) := by
  have e := matrixPower_intertwine k hp hv act.eqSymm
  have u := matrixPower_cancel k hp inv
  ipra_enter [z] with [hp,hv,nz,e,u]
  have h := le_trans Common.one_le_two hp
  apply nz.impE
  exact ipra_chain [← left_restore hp u hv, mul_eq _ _ _ _ (.eqRefl _) e,
    mul_eq _ _ _ _ (.eqRefl _) (mul_eq _ _ _ _ (.eqRefl _) z),
    mul_eq _ _ _ _ (.eqRefl _) (mul_zero _ _ _ _ h), mul_zero _ _ _ _ h]

theorem split_maps_ne_zero (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le one t)
    (inv : Γ ⊢[PRAAx] mul p t m t R V ≐ unit p t) :
    Γ ⊢[PRAAx] neg (R ≐ zero) ⋏ neg (V ≐ zero) := by
  have h := le_trans Common.one_le_two hp
  have nz := unit_ne_zero hp ht
  refine .andI ?_ ?_
  · ipra_enter [z] with [inv,h,nz]
    exact nz.impE (ipra_chain [← inv,mul_eq _ _ _ _ z (.eqRefl _),zero_mul_matrix _ _ _ _ h])
  · ipra_enter [z] with [inv,h,nz]
    exact nz.impE (ipra_chain [← inv,mul_eq _ _ _ _ (.eqRefl _) z,mul_zero _ _ _ _ h])

#print axioms matrixPower_ne_zero_of_subspace
#print axioms matrixPower_ne_zero_of_quotient
#print axioms split_maps_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
