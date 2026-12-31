import IPRADerivations.Algebra.QuadraticFrameLinear
import IPRADerivations.Algebra.QuadraticMatrixBlocks
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRepresentation

/-! # Applying the cyclotomic change of frame

The frame data consist of U² and V² polynomials with quadratic
coefficients. Apply the operator computed on the matrix units to
the column of input coefficients. Every output coefficient agrees
with the one obtained by first forming the input matrix and then
multiplying by the two cleared frames. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (frameColumns slotArgs frame_linear twoSided blocks blockArgs blocks_at qt_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def operator (A B : QBody) := frameColumns (target A) basisInput (source B)
def operatorArgs (T P U V x : PTm n) := slotArgs T U V (phi P) (frameArgs P U V x)

def outputArgs (T P U V x r y : PTm n) :=
  blockArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P) (U*V*phi P) r (operatorArgs T P U V x) y

def direct (A B W : QBody) (T P U V x r y p i j k : PTm n) :=
  let w := pairT p (frameArgs P U V x)
  twoSided (target A) (inputMatrix W) (source B) (-ZT.ofNat T) (ZT.ofNat one)
    (U*phi P) (V*phi P) (i*phi P+k) j w (inputArgs P V r y) w

def evaluation (A B W : QBody) (T P U V x r y p i j k : PTm n) :=
  QT.eqFm ((blocks (operator A B) W).cell (i*V+j) k (pairT p (outputArgs T P U V x r y)))
    (direct A B W T P U V x r y p i j k)

theorem evaluate (A B W : QBody) (T P U V x r y p i j k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j V) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] evaluation A B W T P U V x r y p i j k := by
  have h := input_represents W (-ZT.ofNat T) (ZT.ofNat one) P U V x p r y hp
  exact qt_trans (blocks_at (operator A B) W (-ZT.ofNat T) (ZT.ofNat one)
    (phi P) (U*V*phi P) r (operatorArgs T P U V x) y p (i*V+j) k)
    (frame_linear (target A) basisInput (source B) W (inputMatrix W) T U V (phi P) _
      p (frameArgs P U V x) y (inputArgs P V r y) i j k r hj hk h)

#print axioms evaluate

end LeanProofs.IPRA.Analysis.CyclotomicFrame
