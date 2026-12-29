import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualRight

/-! # Powers after removing a preserved frame

For a map B preserving V, any row F killing V sees the same powers
of B and (I − V L) B. Thus an invertible B precludes nilpotence
of the latter whenever a nonzero such row exists. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t l V F B D R : PTm n}

theorem residual_power_rows (L k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m l))
    (fv : Γ ⊢[PRAAx] mul p t m l F V ≐ zero)
    (bv : Γ ⊢[PRAAx] mul p m m l B V ≐ mul p m l l V D) :
    Γ ⊢[PRAAx] mul p t m m F (matrixPower p m (mul p m m m (residual p m l V L) B) k) ≐
      mul p t m m F (matrixPower p m B k) := by
  ipra_induct k using [subst_mul,subst_residual,subst_matrixPower]
  · ipra_rw* [matrixPower_zero] using [subst_mul]
  ipra_step [ih] with [hp,hv,fv,bv] using [subst_size,subst_mul,subst_residual,subst_matrixPower]
  ipra_scope i sh Δ shifting [L]
  have h := le_trans Common.one_le_two hp
  have fix := mul_residual_of_zero L' hp (mul_lt _ _ _ _ _ h)
    (mul_kills_of_intertwine h fv (matrixPower_intertwine i hp hv bv))
  exact ipra_chain [mul_eq _ _ _ _ (.eqRefl _) (matrixPower_succ_right _ _ _ hp),
    ← mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ ih (.eqRefl _),
    ← mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ fix (.eqRefl _),mul_assoc _ _ _ _ _ _ _ h,
    ← mul_eq _ _ _ _ (.eqRefl _) (matrixPower_succ_right _ _ _ hp)]

theorem residual_power_ne_zero (L k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m l)) (hf : Γ ⊢[PRAAx] lt F (size p t m))
    (f : Γ ⊢[PRAAx] neg (F ≐ zero)) (fv : Γ ⊢[PRAAx] mul p t m l F V ≐ zero)
    (bv : Γ ⊢[PRAAx] mul p m m l B V ≐ mul p m l l V D)
    (inv : Γ ⊢[PRAAx] mul p m m m B R ≐ unit p m) :
    Γ ⊢[PRAAx] neg (matrixPower p m (mul p m m m (residual p m l V L) B) k ≐ zero) := by
  have e := residual_power_rows L k hp hv fv bv
  have u := matrixPower_cancel k hp inv
  ipra_enter [z] with [hp,hf,f,e,u]
  have h := le_trans Common.one_le_two hp
  have q := ipra_chain [← e, mul_eq _ _ _ _ (.eqRefl _) z, mul_zero _ _ _ _ h]
  exact f.impE (ipra_chain [← mul_unit hp hf, ← mul_eq _ _ _ _ (.eqRefl _) u,
    ← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ q (.eqRefl _),zero_mul_matrix _ _ _ _ h])

#print axioms residual_power_rows
#print axioms residual_power_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
