import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalMaximality
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorApproximation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderEquivalence

/-! # Local maximality at a ramified tensor step

The same generator used for the descent of idempotents controls
multiplication preserving an arbitrary full ideal. -/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMetricGraph (tensorBasis simpleTensor ramified tensor_radical)

theorem tensor_maximal_at {n : ℕ} {Γ : List (Fm PTm n)}
    {p S T E F a b h k d i j c A X : PTm n}
    (ord : Γ ⊢[PRAAx] orderData (tensorBasis E F h k) (simpleTensor a b h k) (h*k) c)
    (args : Γ ⊢[PRAAx] ramified p S T E F a b h k d i j)
    (ide : Γ ⊢[PRAAx] fullIdeal (tensorBasis E F h k) A (h*k))
    (ix : Γ ⊢[PRAAx] integerRect X (h*k) one)
    (w : Γ ⊢[PRAAx] stabilizes (tensorBasis E F h k) A (h*k) X p) :
    Γ ⊢[PRAAx] latticeMem (border p (h*k)) (h*k) X := by
  have r := tensor_radical args
  unfold ramified at args
  ipra_rcases args as ⟨hp,_,_,_,rt,_,_,nil,_,_,_,_,_,_⟩
  exact radical_maximal_at ord hp r rt nil ide ix w

theorem MaximalAt.of_ramified {M : PRAModel} {x : M.V}
    {p S T E F a b h k d i j c : PTm 1}
    (ord : orderData (tensorBasis E F h k) (simpleTensor a b h k) (h*k) c ∈ theory M x)
    (args : ramified p S T E F a b h k d i j ∈ theory M x) :
    MaximalAt M x (tensorBasis E F h k) (h*k) p := by
  intro A X ide ix w
  exact ipra_fact [ord,args,ide,ix,w] => tensor_maximal_at ord args ide ix w

theorem OrderProgram.same_of_ramified {Γ : List (Fm PTm 1)}
    {p S T E F a b h k d i j c : PTm 1}
    (ord : Γ ⊢[PRAAx] orderData (tensorBasis E F h k) (simpleTensor a b h k) (h*k) c)
    (args : Γ ⊢[PRAAx] ramified p S T E F a b h k d i j) :
    let O : OrderProgram := ⟨tensorBasis E F h k,simpleTensor a b h k,h*k,c⟩
    Γ ⊢[PRAAx] O.sameAt p := by
  intro O
  have r := tensor_radical args
  unfold ramified at args
  ipra_rcases args as ⟨hp,_,_,_,rt,_,_,nil,_,_,_,_,_,_⟩
  exact OrderProgram.same_of_radical (s := O) ord hp r rt nil

#print axioms OrderProgram.same_of_ramified
#print axioms tensor_maximal_at
#print axioms MaximalAt.of_ramified

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
