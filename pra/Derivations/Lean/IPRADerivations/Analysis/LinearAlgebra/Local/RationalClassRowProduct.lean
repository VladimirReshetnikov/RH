import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelRowEdge

/-! # Multiplying a row of the class table

The complementary address gives a target whose kernel contains the
image row. The size grows by the degree measured in the reference
ideal, and division in the target recovers the original word. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v i k : PTm 1}

theorem class_product (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one)
    (small : Γ ⊢[PRAAx] le (kernelDegree E A d T m * classSize E e d D v i k) v) :
    let j := kernelAddress E e d D S m i
    let l := classPush E e d D T S m v i k
    Γ ⊢[PRAAx] (classRow E e d D v j l ≐ one) ⋏ rowTest E e d D T m v j l ⋏
      (classSize E e d D v j l ≐ kernelDegree E A d T m * classSize E e d D v i k) ⋏
      (classPull E e d D T m v j l ≐ k) := by
  intro j l
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp h as ⟨hi,hk⟩
  ipra_rcases kernel_target ord pair hi as ⟨hj,back,hit⟩
  ipra_rcases row_edge ord a pair hi hj as ⟨b,c,p,inc,degree⟩
  have scale := congrMul degree (.eqRefl (classSize E e d D v i k))
  have fit := le_congr scale.eqSymm (.eqRefl v) small
  ipra_rcases push_row ord p b hit c inc hk fit as ⟨hl,mem,_,size⟩
  have on := (classRow_iff E e d D v j l).iffMpr (.andI hj hl)
  have inv := (classPull_at v l back).eqTrans (pull_push ord p b hit c inc hk fit)
  exact ipra_and [on,mem,size.eqTrans scale,inv]

#print axioms class_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
