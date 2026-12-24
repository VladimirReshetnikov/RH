import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelRowEdge

/-! # Dividing an accepted row by a multiplication kernel

The lattice test on the target gives an accepted preimage in the
source class. The index measured on the reference ideal recovers
the target size, and pushing the preimage returns the same word. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v j l : PTm 1}

theorem class_division (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (h : Γ ⊢[PRAAx] classRow E e d D v j l ≐ one)
    (test : Γ ⊢[PRAAx] rowTest E e d D T m v j l) :
    let i := kernelAddress E e d D T m j
    let k := classPull E e d D T m v j l
    Γ ⊢[PRAAx] (classRow E e d D v i k ≐ one) ⋏
      le (kernelDegree E A d T m * classSize E e d D v i k) v ⋏
      (classSize E e d D v j l ≐ kernelDegree E A d T m * classSize E e d D v i k) ⋏
      (classPush E e d D T S m v i k ≐ l) := by
  intro i k
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp h as ⟨hj,hl⟩
  ipra_rcases kernel_source ord pair hj as ⟨hi,back,hit⟩
  ipra_rcases row_edge ord a pair hi hj as ⟨b,c,ker,inc,degree⟩
  ipra_rcases pull_row ord ker b hit c inc hl test as ⟨hk,_,size⟩
  ipra_rcases push_pull ord ker b hit c inc hl test as ⟨small,undo⟩
  have step := congrMul degree (.eqRefl (classSize E e d D v i k))
  exact ipra_and [(classRow_iff E e d D v i k).iffMpr (.andI hi hk),
    le_congr step (.eqRefl v) small, size.eqTrans step,
    (classPush_at T v k back).eqTrans undo]

#print axioms class_division

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
