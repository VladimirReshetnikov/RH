import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductConjugate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm

/-! # Absolute norm of a cyclic product

Every step multiplies the absolute norm by the norm of the input.
The length may differ from the period of the action. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalIntegralRepresentation (orderData subst_orderData norm subst_norm norm_congr norm_product
  norm_unit)
open RationalMatrixAlgebra (matEq subst_matEq identityMat subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D S N X : PTm n}

theorem orbitProduct_norm_step (j : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (is' : Γ ⊢[PRAAx] integerRect S d d) (act : Γ ⊢[PRAAx] respects E S d)
    (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] norm E d (orbitProduct E e S d X (succ j)) ≐
      norm E d (orbitProduct E e S d X j) * norm E d X := by
  have base := ord.andE₂.andE₁
  have iz := orbitProduct_integer j base ord.andE₂.andE₂.andE₁ is' ix
  exact ipra_chain [norm_congr E (orbitProduct_succ E e S d X j),
    ← norm_product ord.andE₁.andE₁.andE₁ base ix (integer_mul is' iz),
    congrMul (.eqRefl (norm E d X)) (conjugate_norm ord is' act hn period iz),
    mul_comm _ _]

theorem orbitProduct_norm (j : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (is' : Γ ⊢[PRAAx] integerRect S d d) (act : Γ ⊢[PRAAx] respects E S d)
    (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] norm E d (orbitProduct E e S d X j) ≐ pw (norm E d X) j := by
  ipra_induct j using [subst_norm,subst_orbitProduct,pw,subst_ap2]
  · exact ipra_chain [norm_congr E (orbitProduct_zero E e S d X),
      norm_unit ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁,
      ← pw_zero (norm E d X)]
  · ipra_step [ih] with [ord,is',act,hn,period,ix] using [subst_norm,subst_orbitProduct,pw,
      subst_ap2,subst_orderData,subst_integerRect,subst_respects,subst_matEq,subst_power,subst_identityMat]
    exact ipra_chain [orbitProduct_norm_step _ ord is' act hn period ix,
      congrMul ih (.eqRefl _),← pw_succ _ _]

#print axioms orbitProduct_norm_step
#print axioms orbitProduct_norm

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
