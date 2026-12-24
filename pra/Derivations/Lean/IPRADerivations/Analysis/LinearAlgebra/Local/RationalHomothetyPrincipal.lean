import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalFactorTransfer

/-! # Principal ideal comparisons under a homothety

Divisibility is equivalent on the two sides because the same
integral quotient works on both sides. Applying this in both
orders preserves and reflects the principal ideals of the members. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y Z P Q b : PTm n}

theorem homothety_divides (ord : Γ ⊢[PRAAx] orderData E e d D)
    (lx : Γ ⊢[PRAAx] neg (vecZero X d)) (hb : Γ ⊢[PRAAx] le one b)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (iq : Γ ⊢[PRAAx] integerRect Q d one)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (h : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one)
    (k : Γ ⊢[PRAAx] matEq (algMul E d X P) (scaleMat (natCode b) Q d one) d one) :
    Γ ⊢[PRAAx] Fm.iff (principalMem E d Y P) (principalMem E d Z Q) := by
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,_,_,hd⟩
  have alg := field.andE₁.andE₁
  have ny := norm_nonzero field ly
  have nz := norm_nonzero field (image_live field lx ly h)
  refine .iffI (.impI ?_) (.impI ?_)
  · have f := principal_quotient base.wk iy.wk ny.wk ip.wk Prf.hyp0
    exact principal_of_product base.wk iz.wk nz.wk iq.wk hd.wk f.andE₁
      (right_factor_transfer alg.wk hb.wk h.wk k.wk f.andE₂)
  · have f := principal_quotient base.wk iz.wk nz.wk iq.wk Prf.hyp0
    exact principal_of_product base.wk iy.wk ny.wk ip.wk hd.wk f.andE₁
      (right_factor_reflect alg.wk (norm_nonzero field lx).wk h.wk k.wk f.andE₂)

theorem homothety_principal (ord : Γ ⊢[PRAAx] orderData E e d D)
    (lx : Γ ⊢[PRAAx] neg (vecZero X d)) (hb : Γ ⊢[PRAAx] le one b)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (iq : Γ ⊢[PRAAx] integerRect Q d one)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d)) (lp : Γ ⊢[PRAAx] neg (vecZero P d))
    (h : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one)
    (k : Γ ⊢[PRAAx] matEq (algMul E d X P) (scaleMat (natCode b) Q d one) d one) :
    Γ ⊢[PRAAx] Fm.iff (samePrincipal E d Y P) (samePrincipal E d Z Q) := by
  have f := homothety_divides ord lx hb iy iz ip iq ly h k
  have g := homothety_divides ord lx hb ip iq iy iz lp k h
  exact .iffI (.impI (.andI (f.wk.iffMp Prf.hyp0.andE₁) (g.wk.iffMp Prf.hyp0.andE₂)))
    (.impI (.andI (f.wk.iffMpr Prf.hyp0.andE₁) (g.wk.iffMpr Prf.hyp0.andE₂)))

#print axioms homothety_divides
#print axioms homothety_principal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
