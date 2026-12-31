import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalMaximality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReducedRadical

/-! # Local maximality when reduction modulo p is reduced -/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixValuation (reducedAt reduced_radical)

theorem reduced_maximal_at {n : ℕ} {Γ : List (Fm PTm n)} {E a d b p A X : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a d b) (hp : Γ ⊢[PRAAx] prime p)
    (red : Γ ⊢[PRAAx] reducedAt p E d)
    (ide : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] stabilizes E A d X p) :
    Γ ⊢[PRAAx] latticeMem (border p d) d X := by
  ipra_rcases reduced_radical hp ord.andE₁.andE₁ red as ⟨r,t,nil⟩
  exact radical_maximal_at ord hp r t nil ide ix h

theorem MaximalAt.of_reduced {M : PRAModel} {x : M.V} {E a d b p : PTm 1}
    (ord : orderData E a d b ∈ theory M x) (hp : prime p ∈ theory M x)
    (red : reducedAt p E d ∈ theory M x) :
    MaximalAt M x E d p := by
  intro A X ide ix h
  exact ipra_fact [ord,hp,red,ide,ix,h] => reduced_maximal_at ord hp red ide ix h

#print axioms reduced_maximal_at
#print axioms MaximalAt.of_reduced

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
