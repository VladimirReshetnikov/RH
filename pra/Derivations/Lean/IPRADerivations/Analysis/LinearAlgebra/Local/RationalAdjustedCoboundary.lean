import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedWitness

/-! # Recovering a coboundary from two adjusted witnesses

Apply the action to (sγ')v = fγ with f fixed. The two witness
equations then give the same multiple of w' · Sv and w · v.
The common multiplier D · (sγ') is nonzero. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalAlgebraQuotient (view scalar)
open RationalCyclicProduct (respects respects_at)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm matMul_congr_right matMul_congr_left)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg regRep_congr_matEq)

section
variable {k : ℕ} {Γ : List (Fm PTm k)} {E e d K S C D w w' γ γ' f s v : PTm k}

private theorem fixed_link (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (fix : Γ ⊢[PRAAx] matEq (matMul S f d d one) f d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d (scaleMat (natCode s) γ' d one) v)
      (algMul E d f γ) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d (scaleMat (natCode s) (matMul S γ' d d one) d one)
      (matMul S v d d one)) (algMul E d f (matMul S γ d d one)) d one :=
  ipra_chain matEq_trans [
    matMul_congr_left (matMul S v d d one) d d one (regRep_congr_matEq (E := E)
      (matEq_symm (scaleMat_mul_left (natCode s) S γ' d d one))),
    matEq_symm (respects_at c act (scaleMat (natCode s) γ' d one) v),
    matMul_congr_right S d d one eq,
    respects_at c act f γ,
    matMul_congr_left (matMul S γ d d one) d d one (regRep_congr_matEq (E := E) fix)]

private theorem coboundary_cancel {G G' V : PTm k}
    (ord : Γ ⊢[PRAAx] orderData E e d K)
    (ld : Γ ⊢[PRAAx] neg (vecZero D d)) (lg : Γ ⊢[PRAAx] neg (vecZero γ' d))
    (hs : Γ ⊢[PRAAx] le one s)
    (a : Γ ⊢[PRAAx] matEq (algMul E d C G) (algMul E d (algMul E d D w) γ) d one)
    (b : Γ ⊢[PRAAx] matEq (algMul E d C G') (algMul E d (algMul E d D w') γ') d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d (scaleMat (natCode s) γ' d one) v)
      (algMul E d f γ) d one)
    (link : Γ ⊢[PRAAx] matEq (algMul E d (scaleMat (natCode s) G' d one) V)
      (algMul E d f G) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d w' V) (algMul E d w v) d one := by
  have c := ord.andE₁.andE₁
  have live := product_live ord.andE₁ ld (scaled_live c hs lg)
  apply cancel_left (norm_nonzero ord.andE₁ live)
  change Γ ⊢[PRAAx] matEq
    (algMul E d (algMul E d D (scaleMat (natCode s) γ' d one)) (algMul E d w' V))
    (algMul E d (algMul E d D (scaleMat (natCode s) γ' d one)) (algMul E d w v)) d one
  ipra_alg_expr c with [a,b,eq,link]
  linear_combination view c C * link + view c f * a -
    scalar c (natCode s) * view c V * b - view c D * view c w * eq

end

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S C D w w' γ γ' n f s v : PTm 1}

theorem AdjustedWitness.coboundary (h : AdjustedWitness M x p S C D w γ)
    (h' : AdjustedWitness M x p S C D w' γ') (t : PeriodicAction M x p S n)
    (fix : matEq (matMul S f p.d p.d one) f p.d one ∈ theory M x)
    (hs : le one s ∈ theory M x)
    (eq : matEq (algMul p.E p.d (scaleMat (natCode s) γ' p.d one) v)
      (algMul p.E p.d f γ) p.d one ∈ theory M x) :
    matEq (algMul p.E p.d w' (matMul S v p.d p.d one)) (algMul p.E p.d w v)
      p.d one ∈ theory M x := by
  ipra_derive [ord := t.source,act := t.action,ld := h.right_live,lg := h'.live,
    a := h.equation,b := h'.equation,fix,hs,eq]
  exact coboundary_cancel ord ld lg hs a b eq (fixed_link ord.andE₁.andE₁ act fix eq)

#print axioms AdjustedWitness.coboundary

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
