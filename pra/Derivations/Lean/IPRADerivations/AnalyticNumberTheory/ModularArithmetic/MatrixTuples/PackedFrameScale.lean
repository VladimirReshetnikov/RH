import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedNaturalScalar
import IPRADerivations.Core.Chain

/-! # Scaling a split summand of a packed module

For Y X = I, the map (I − X Y) + X (a I) Y scales the image of X
and fixes the kernel of Y. Both statements allow rectangular frames. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k d X Y V : PTm n}

def frameScale (p m k X Y a : PTm n) :=
  perturb p m k m (residual p m k X Y) (mul p m k k X (scalarMatrix p k a)) Y

ipra_subst frameScale [subst_perturb,subst_residual,subst_mul,subst_scalarMatrix]

theorem frameScale_lt (m k X Y a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (frameScale p m k X Y a) (size p m m) :=
  perturb_lt _ _ _ _ _ _ hp

theorem frameScale_image (a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m k)) (hy : Γ ⊢[PRAAx] mul p k m k Y X ≐ unit p k) :
    Γ ⊢[PRAAx] mul p m m k (frameScale p m k X Y a) X ≐ mul p m k k X (scalarMatrix p k a) := by
  have h := le_trans Common.one_le_two hp
  have b := mul_lt m k k X (scalarMatrix p k a) h
  exact ipra_chain [perturb_mul _ _ _ _ _ _ _ _ h,
    add_eq _ _ _ (residual_kills hp hx hy)
      ((mul_eq _ _ _ _ (.eqRefl _) hy).eqTrans (mul_unit hp b)),
    add_comm _ _ _ _ h, add_zero h b]

theorem frameScale_fixes (X a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m d)) (hz : Γ ⊢[PRAAx] mul p k m d Y V ≐ zero) :
    Γ ⊢[PRAAx] mul p m m d (frameScale p m k X Y a) V ≐ V :=
  (perturb_fixed _ _ _ (le_trans Common.one_le_two hp) hz).eqTrans (residual_fixes X hp hv hz)

#print axioms frameScale_lt
#print axioms frameScale_image
#print axioms frameScale_fixes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
