import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitAction
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.QuadraticFractionProjection

/-! # A single Fourier mean for the two cyclotomic tests

The input column has clearing denominator H. The mixed column uses the
power projector modulo H M². Its mean tests both branches at once, and
success supplies a quotient for each entry of the original column
multiplied by the conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.FiniteFourier

open_ipra
open LeanProofs.IPRA.Algebra
open HermitianForms (norm)
open QuadraticPrimitive (disc inverse)
open QuadraticPrincipalIdeal (integralBit dividesColumn fraction_column norm_square)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator (eventual)
open CyclotomicTraceDerivative
  (rank splitReal splitImag splitArgs splitBit differentBit split_eventual recovery split_recovery)
open LeanProofs.IPRA.ZB (quotientRow)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalNaturalScale (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitLaw (f g : ZB) (k T H M x t i : PTm n) (π : QT n) :=
  let a := -ZT.ofNat T
  let b := ZT.ofNat one
  let η := QT.mul a b π π
  let D := M*M
  let K := H*D
  let N := rank k
  let z := splitBit f g k T K x η
  let r := splitReal f g
  let s := splitImag f g
  let u := splitArgs k T K x
  Fm.iff (le one z) (eventual f g T K N x η ⋏ le one (differentBit f g k T K x η)) ⋏
    Fm.iff (le one z) (le one (integralBit r s H N u) ⋏
      dividesColumn (quotientRow r) (quotientRow s) a b η D N (pairT H u)) ⋏
    distanceBounded (fractionMean r s η D H N u t) (naturalPoint z) one (pw D N * unit t) ⋏
    (lt i N ⟶ recovery f g k T H D x i η)

theorem split_projection (f g : ZB) (k T H M x t i : PTm n) (π : QT n)
    (A B e h : ZT n) (hm : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) π) (ZT.ofNat M))
    (hb : Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] inverse (disc (-ZT.ofNat T) (ZT.ofNat one)) M e h) :
    Γ ⊢[PRAAx] splitLaw f g k T H M x t i π := by
  have hp := Common.one_le_mul _ _ hm hm
  have hs := norm_square _ _ _ _ hn
  refine .andI (split_eventual f g k T _ x _ (Common.one_le_mul _ _ hh hp)) ?_
  refine .andI (fraction_column _ _ _ _ _ _ _ _ _ hp hh hs) ?_
  refine .andI (fraction_projection _ _ _ _ π M H _ _ t _ A B e h hm hh hn hb hd
    (Common.eqb_le_one _ _) (.iffRefl _)) ?_
  exact .impI (split_recovery f g k T H _ x i _ hh.wk hp.wk hs.wk Prf.hyp0)

#print axioms split_projection

end LeanProofs.IPRA.Analysis.FiniteFourier
