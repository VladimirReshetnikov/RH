import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderProgram

/-! # Comparison with the original order

Keep the numerator matrix and common denominator of the basis
change. Every original integral element has integral coordinates
in the enlarged order. The identity and products agree after
clearing the denominator. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {Γ : List (Fm PTm 1)} {p : OrderProgram} {B T X m : PTm 1}

theorem OrderProgram.basis_data (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Γ ⊢[PRAAx] integerRect p.basis p.d p.d ⋏ le one (weight p.basis p.d) ⋏
      matEq (matMul p.basis p.enlarged.e p.d p.d one)
        (scaleMat (natCode p.denom) p.e p.d one) p.d one := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a,hc,_⟩
  have f := stage_full ord a hc (le_refl _)
  exact ipra_and [f.andE₁,f.andE₂,(over_unit ord a hc).andE₂]

theorem OrderProgram.basis_contains (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one) :
    Γ ⊢[PRAAx] latticeMem p.basis p.d (scaleMat (natCode p.denom) X p.d one) := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a,hc,_⟩
  exact stabilizer_contains ord a hc ix

theorem OrderProgram.basis_change (X : PTm 1) (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode p.denom) p.basis p.d p.d)
      (regRep p.enlarged.E p.d X) p.d p.d p.d)
      (multiplied p.E p.basis p.d (matMul p.basis X p.d p.d one)) p.d p.d := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a,hc,u⟩
  have f := stage_full ord a hc (le_refl _)
  exact over_change X ord f.andE₁ f.andE₂ hc (stabilizer_closure ord a hc u)

#print axioms OrderProgram.basis_data
#print axioms OrderProgram.basis_contains
#print axioms OrderProgram.basis_change

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
