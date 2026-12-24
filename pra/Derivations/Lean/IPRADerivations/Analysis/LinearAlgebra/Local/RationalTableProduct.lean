import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedKernel
import IPRADerivations.Foundations.IntervalBranch

/-! # A multiplication program with one overflow value

Use the endpoint of the reserved interval for every unused input
and every product above the cutoff. A product exactly at the cutoff
is retained. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S m C v r : PTm n}

def tableProduct (E e d D A T S m C v r : PTm n) :=
  IntervalBranch.below r (rowTotal E e d D v v)
    (IntervalBranch.below v (kernelDegree E A d T m * indexSize E e d D v r)
      (C*v) (indexPush E e d D T S m v r)) (C*v)

ipra_subst tableProduct [IntervalBranch.subst_below,subst_rowTotal,
  subst_kernelDegree,subst_indexSize,subst_indexPush]

theorem tableProduct_at (S C : PTm n) (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (fit : Γ ⊢[PRAAx] le (kernelDegree E A d T m * indexSize E e d D v r) v) :
    Γ ⊢[PRAAx] tableProduct E e d D A T S m C v r ≐ indexPush E e d D T S m v r :=
  (IntervalBranch.of_lt _ _ hr).eqTrans (IntervalBranch.of_le _ _ fit)

theorem product_input (h : Γ ⊢[PRAAx] lt (tableProduct E e d D A T S m C v r) (C*v)) :
    Γ ⊢[PRAAx] lt r (rowTotal E e d D v v) ⋏
      le (kernelDegree E A d T m * indexSize E e d D v r) v := by
  unfold tableProduct at h
  ipra_rcases lt_or_le r (rowTotal E e d D v v) as hr | hr with [h]
  · have inside := lt_congr (IntervalBranch.of_lt _ _ hr) (.eqRefl _) h
    refine .andI hr ?_
    ipra_rcases lt_or_le v (kernelDegree E A d T m * indexSize E e d D v r) as big | fit with [inside]
    · exact le_lt_absurd _ (Order.le_of_eq (IntervalBranch.of_lt _ _ big).eqSymm) inside
    · exact fit
  · exact le_lt_absurd _ (Order.le_of_eq (IntervalBranch.of_le _ _ hr).eqSymm) h

#print axioms subst_tableProduct
#print axioms tableProduct_at
#print axioms product_input

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
