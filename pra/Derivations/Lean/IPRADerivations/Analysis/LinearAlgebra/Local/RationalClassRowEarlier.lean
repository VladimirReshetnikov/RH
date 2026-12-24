import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelRowEdge
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealEarlier

/-! # Transport a separated divisibility test through class multiplication

For a different prime above the same integer, a split of the identity
can still separate the two tests. Only this separation is needed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v i j k l : PTm 1}
variable {P n U V F W : PTm 1}

theorem class_earlier (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (hn : Γ ⊢[PRAAx] le one n)
    (sep : Γ ⊢[PRAAx] separates E e d T m P n U V F W)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one)
    (small : Γ ⊢[PRAAx] le (kernelDegree E A d T m * classSize E e d D v i k) v) :
    let j := kernelAddress E e d D S m i
    let l := classPush E e d D T S m v i k
    Γ ⊢[PRAAx] Fm.iff (rowTest E e d D P n v j l) (rowTest E e d D P n v i k) := by
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp h as ⟨hi,hk⟩
  ipra_rcases kernel_target ord pair hi as ⟨hj,_,hit⟩
  ipra_rcases row_edge ord a pair hi hj as ⟨b,c,_,_,degree⟩
  have scale := congrMul degree (.eqRefl (classSize E e d D v i k))
  exact push_earlier ord c pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁ ip hn sep b hit hk
    (le_congr scale.eqSymm (.eqRefl v) small)

#print axioms class_earlier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
