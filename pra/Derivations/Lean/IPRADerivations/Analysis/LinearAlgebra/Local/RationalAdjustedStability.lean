import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedWitness
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalImage

/-! # Stability of a principal multiple under a periodic action

For Z in R, a witness D · SZ = C · Y with Y in R yields
S(γZ) = γ(wY). Integrality of w keeps wY in R. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalAlgebraQuotient (view)
open RationalCyclicProduct (respects_at)
open RationalIntegralBlocks (integer_mul)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra (matEq matMul matMul_congr_right matEq_trans)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

private theorem adjusted_product {k : ℕ} {Γ : List (Fm PTm k)}
    {E e d K C D w γ G V Y : PTm k}
    (ord : Γ ⊢[PRAAx] orderData E e d K) (lc : Γ ⊢[PRAAx] neg (vecZero C d))
    (eq : Γ ⊢[PRAAx] matEq (algMul E d C G) (algMul E d (algMul E d D w) γ) d one)
    (link : Γ ⊢[PRAAx] matEq (algMul E d D V) (algMul E d C Y) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d G V) (algMul E d γ (algMul E d w Y)) d one := by
  apply cancel_left (norm_nonzero ord.andE₁ lc)
  change Γ ⊢[PRAAx] matEq (algMul E d C (algMul E d G V))
    (algMul E d C (algMul E d γ (algMul E d w Y))) d one
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [eq,link]
  linear_combination view c V * eq + view c w * view c γ * link

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S C D w γ n R : PTm 1}

theorem AdjustedWitness.stable (h : AdjustedWitness M x p S C D w γ)
    (t : PeriodicAction M x p S n) (a : fullIdeal p.E R p.d ∈ theory M x)
    (step : ∀ {Z}, InIdeal M x R p.d Z → ∃ Y, InIdeal M x R p.d Y ∧
      matEq (algMul p.E p.d D (matMul S Z p.d p.d one))
        (algMul p.E p.d C Y) p.d one ∈ theory M x) :
    MapsIdeal M x (multiplied p.E R p.d γ) (multiplied p.E R p.d γ) p.d S := by
  intro X u
  obtain ⟨ix,Z,z,eq⟩ := (in_multiplied_iff t.source a h.integral h.live).mp u
  obtain ⟨Y,y,link⟩ := step z
  refine (in_multiplied_iff t.source a h.integral h.live).mpr
    ⟨ipra_fact [is' := t.integral,ix] => integer_mul is' ix,_,y.left t.source a h.factor,?_⟩
  ipra_derive [ord := t.source,act := t.action,lc := h.left_live,twist := h.equation,eq,link]
  exact ipra_chain matEq_trans [matMul_congr_right S p.d p.d one eq,
    respects_at ord.andE₁.andE₁ act γ Z,adjusted_product ord lc twist link]

#print axioms AdjustedWitness.stable

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
