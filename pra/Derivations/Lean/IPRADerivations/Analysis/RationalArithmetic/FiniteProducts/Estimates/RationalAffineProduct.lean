import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceInitial
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Core.InductTactics

/-! # Rational products of integer affine factors

Identify a rational product with order zero in the difference
program. The stored row length stays fixed while the product
grows. No normalization assumption on the input codes is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineProduct

open_ipra
open AffineDifference (subst_D)
open RationalArithmetic (represents subst_represents)
open RationalFiniteProduct (product subst_product product_succ product_zero)
open RationalRepresentations (scalar_congr represents_multiply)
open RowVariation (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem extend (A B : ZT 2) (F : PTm 2) (d k i x y : PTm n)
    (h : Γ ⊢[PRAAx] represents (product F k x) (AffineDifference.D A B d k zero i y) one)
    (factor : Γ ⊢[PRAAx] represents (inst2 F k x)
      (entry A k y + ZT.ofNat i * entry B k y) one) :
    Γ ⊢[PRAAx] represents (product F (succ k) x) (AffineDifference.D A B d (succ k) zero i y) one := by
  refine scalar_congr (product_succ F k x).eqSymm ?_ (one_mul one)
    (represents_multiply _ _ _ _ _ _ h factor)
  ipra_zlc -AffineDifference.product_succ A B d k i y

theorem product_represents (A B : ZT 2) (F : PTm 2) (d N i x y : PTm n)
    (factors : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 F (var 0) (Syn.shift x))
        (entry A (var 0) (Syn.shift y) + ZT.ofNat (Syn.shift i) * entry B (var 0) (Syn.shift y)) one)) :
    Γ ⊢[PRAAx] represents (product F N x) (AffineDifference.D A B d N zero i y) one := by
  ipra_induct_upto N (by trivial) using [subst_product,subst_D,subst_represents]
  · refine scalar_congr (product_zero F x).eqSymm ?_ (.eqRefl _) (RationalSignedInteger.natCode_represents one)
    ipra_zlc -AffineDifference.product_zero A B d i y
  · exact extend _ _ _ _ _ _ _ _ Prf.hyp1 factors.atBoundedStep

#print axioms product_represents

end LeanProofs.IPRA.Analysis.RationalAffineProduct
