import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRoot
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Core.LogicTactics

/-! # Dyadic root bounds for embedded rationals

For a nonzero rational y, the computed fraction bounds the e-th root
of |y| from above. The reverse inequality controls the cost of using
this fraction even when the code for y is unreduced. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf denominatorOf_positive
  subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rootCapTop (y e : PTm n) := rootTop (zabs (numeratorOf y)) e

def rootCapBottom (y e : PTm n) := rootBottom (denominatorOf y) e

ipra_subst rootCapTop [subst_rootTop,subst_zabs,subst_numeratorOf]
ipra_subst rootCapBottom [subst_rootBottom,subst_denominatorOf]

theorem dyadic_root_cap (y e : PTm n) (hy : Γ ⊢[PRAAx] nonzero y)
    (he : Γ ⊢[PRAAx] le one e) :
    let A := rootCapTop y e
    let B := rootCapBottom y e
    Γ ⊢[PRAAx] le one A ⋏ le one B ⋏ bounded (embed y) (pw A e) (pw B e) ⋏
      le (denominatorOf y*pw A e) (pw two (two*e)*zabs (numeratorOf y)*pw B e) := by
  intro A B
  ipra_rcases dyadic_root (zabs (numeratorOf y)) (denominatorOf y) e hy
    (denominatorOf_positive y) he as ⟨ha,hb,lo,hi⟩
  refine .andI ha (.andI hb (.andI ?_ hi))
  exact (bounded_embed_iff y (pw A e) (pw_one_le hb e)).iffMpr
    (le_congr (.eqRefl _) (mul_comm _ _) lo)

#print axioms dyadic_root_cap

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
