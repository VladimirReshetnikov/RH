import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrameQuotient

/-! Compare only the two frame determinant polynomials. The volume
scalar is the actual trace-field coefficient list. No determinant
on the family of selected and auxiliary vectors appears in the test. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminant (determinant_length)
open GaussianPolynomialMonicCompanion (values_length)
open GaussianRationalMonicProductRemainder (productDecomposition)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (gramPolynomial width gram_represents paired)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def comparison (a : Data n) (P Q T U d W : PTm n) :=
  productDecomposition (polynomial a.F a.degree) (gramPolynomial (frameGram a P Q d))
    (scalarRows a.Z a.degree) W (gramPolynomial (frameGram a T U d))

theorem frame_ratio (a : Data n) (P Q T U d W w : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (e : Γ ⊢[PRAAx] comparison a P Q T U d W) :
    Γ ⊢[PRAAx] paired a.F (frameGram a T U d).D (frameGram a P Q d).D a.Z a.degree :=
  paired_modulo a.F a.degree (frameGram a P Q d).D a.Z (frameGram a T U d).D
    (gramPolynomial (frameGram a P Q d)) (scalarRows a.Z a.degree)
    (gramPolynomial (frameGram a T U d)) W (width a) (pred a.degree) (width a) w hm
    (determinant_length _ _ _) ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm))
    (determinant_length _ _ _) hw (gram_represents (frameGram a P Q d) hm)
    (trace_residue a.F a.degree a.volume hm) (gram_represents (frameGram a T U d) hm) e

namespace Frames

variable (f : Frames) (a : TerminalTraceGram.Data 1) (r : PTm 1)

def equation (p x W : PTm n) :=
  comparison (atInput (a.field r) x) (scalarAt f.baseLeft x) (scalarAt f.baseRight x)
    (inst2 f.twistLeft p x) (inst2 f.twistRight p x) (Frames.width a x) W

theorem ratio_of_equation (p x W w : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (e : Γ ⊢[PRAAx] f.equation a r p x W) :
    Γ ⊢[PRAAx] f.ratio a r p x :=
  frame_ratio (atInput (a.field r) x) _ _ _ _ _ _ _ hm hw e

#print axioms frame_ratio
#print axioms ratio_of_equation

end Frames

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
