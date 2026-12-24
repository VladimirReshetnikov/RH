import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Testing the image of an index using the inverse permutation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_iff_iff)
open GaussianRationalPermutationSum (inverse_at)

/-- Only the inverse equations at the source and target are needed. -/
theorem image_iff_at {n : ℕ} {Γ : List (Fm PTm n)} {p b : PTm 2} {z i a c : PTm n}
    (left : Γ ⊢[PRAAx] inst2 b (inst2 p a z) z ≐ a)
    (right : Γ ⊢[PRAAx] inst2 p (inst2 b i z) z ≐ i)
    (eq : Γ ⊢[PRAAx] c ≐ inst2 p a z) :
    Γ ⊢[PRAAx] Fm.iff (c ≐ i) (a ≐ inst2 b i z) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact left.wk.eqSymm.eqTrans (congrInst2 b (eq.wk.eqSymm.eqTrans Prf.hyp0) (.eqRefl z))
  · exact eq.wk.eqTrans ((congrInst2 p Prf.hyp0 (.eqRefl z)).eqTrans right.wk)

theorem image_iff {M : PRAModel} {x : M.V} {p b : PTm 2} {r z i a c : PTm 1}
    (perm : permutes p b r z ∈ theory M x) (hi : lt i r ∈ theory M x)
    (ha : lt a r ∈ theory M x) (eq : (c ≐ inst2 p a z) ∈ theory M x) :
    (c ≐ i) ∈ theory M x ↔ (a ≐ inst2 b i z) ∈ theory M x :=
  mem_iff_iff.mp (ipra_fact [perm,hi,ha,eq] => image_iff_at
    (inverse_at p b r z a perm.andE₂.andE₂.andE₁ ha)
    (inverse_at b p r z i perm.andE₂.andE₂.andE₂ hi) eq)

#print axioms image_iff_at
#print axioms image_iff

end LeanProofs.IPRA.Analysis.RationalPermutationSum
