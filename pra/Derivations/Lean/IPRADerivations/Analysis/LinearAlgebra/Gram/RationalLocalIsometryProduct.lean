import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalRepresentative
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalArrowBits
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Ordered products of integral trace isometries -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalLiftChainExchange (matProd matProd_zero matProd_succ subst_matProd)
open RationalMatrixAlgebra (integralRect_identityMat subst_identityMat subst_matMul)
open RationalSlicedFrame (formula_integralRectB)

ipra_bounded localIsometry (p E a C m h B) as localIsometryB formula_localIsometryB
  using [formula_isometryB,formula_integralRectB]

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C m h : PTm n}

theorem local_isometry_product (U : PTm 2) (d : PTm 1) (N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (hd : Γ ⊢[PRAAx] inst1 d x ≐ m*h)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      localIsometry (Syn.shift p) (Syn.shift E) (Syn.shift a) (Syn.shift C)
        (Syn.shift m) (Syn.shift h) (inst2 U (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] localIsometry p E a C m h (matProd U d N x) := by
  ipra_binduct_upto N (localIsometryB (Syn.shift p) (Syn.shift E) (Syn.shift a) (Syn.shift C)
    (Syn.shift m) (Syn.shift h) (matProd U d (var 0) (Syn.shift x)))
    using [formula_localIsometryB,subst_localIsometry,subst_matProd]
  · ipra_rw [matProd_zero,hd] using [subst_localIsometry,subst_identityMat]
    exact .andI (identity_isometry _ m b.andE₂.andE₁.andE₁) (integralRect_identityMat _ _ hp)
  · ipra_step [ih,hi] with [hp,b,hd] using
      [subst_prime,subst_traceBasis,subst_inst1,subst_localIsometry,subst_matProd]
    ipra_rw [matProd_succ,hd] using [subst_localIsometry,subst_matMul,subst_inst2,subst_matProd]
    exact local_isometry_mul hp b (terms.allOpen.wk.wk.impE hi) ih

#print axioms formula_localIsometryB
#print axioms local_isometry_product

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
