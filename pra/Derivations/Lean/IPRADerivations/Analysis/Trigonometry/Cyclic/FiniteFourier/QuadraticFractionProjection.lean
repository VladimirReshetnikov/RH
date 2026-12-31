import IPRADerivations.Algebra.QuadraticActionResidue
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.GuardedProjection
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.QuadraticPrincipalProjection

/-! # Fourier selection after a rational change of coordinates

Given integral lifts of the two output matrices, first test integrality
of the image divided by H. On success, apply the cyclic character sum
to its exact quotients. Matrices and input can all be replaced by
representatives modulo H M² without increasing the error. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.FiniteFourier

open_ipra
open LeanProofs.IPRA.Algebra
open HermitianForms (norm)
open QuadraticPrimitive (disc inverse)
open QuadraticPrincipalIdeal
  (form imagArgs dividesColumn single_square_iff norm_square integralBit principalBit
    fraction_column principal_action_mod)
open LeanProofs.IPRA.ZB (action actionArgs sameMod matrixMod quotientRow
  digitVector digitMatrix digit_vector digit_matrix)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalNaturalScale (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralSum (f g : ZB) (H N x : PTm n) :=
  ap2 (sumF (ZB.digit (ZB.join f g))) (N+N) (pairT H (ZB.joinArgs N x x))

def fractionMean (f g : ZB) (η : QT n) (D H N x t : PTm n) :=
  guardedMean (form (quotientRow f) (quotientRow g)) D N (imagArgs η (pairT H x)) t
    (integralSum f g H N x)

/-- The target bit can be computed from any other representatives
with the same principal divisibility test. -/
theorem fraction_projection (f g : ZB) (a b : ZT n) (π : QT n) (M H N x t z : PTm n)
    (A B e h : ZT n) (hm : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hb : Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] inverse (disc a b) M e h)
    (hz : Γ ⊢[PRAAx] le z one)
    (he : Γ ⊢[PRAAx] Fm.iff (le one z)
      (le one (principalBit f g a b (QT.mul a b π π) (H*(M*M)) N x))) :
    Γ ⊢[PRAAx] distanceBounded (fractionMean f g (QT.mul a b π π) (M*M) H N x t)
      (naturalPoint z) one (pw (M*M) N * unit t) := by
  have hp := Common.one_le_mul _ _ hm hm
  have c := fraction_column f g a b _ (M*M) H N x hp hh (norm_square a b π M hn)
  have u := single_square_iff (quotientRow f) (quotientRow g) a b π M N (pairT H x)
    A B e h hm hn hb hd
  exact guarded_indicator _ _ _ _ _ (integralSum f g H N x) _ hp hz
    ((he.iffTrans c).iffTrans (.iffAnd (.iffRefl _) u.iffSymm))

/-- The bit and the integral quotient witnesses refer to the original
matrix and input. Only the Fourier computation uses the replacements. -/
def frameLaw (R S U V f g : ZB) (a b : ZT n) (π : QT n) (M H N L p q x y t : PTm n) :=
  let η := QT.mul a b π π
  let D := M*M
  let F := action R f
  let G := action S f
  let w := actionArgs L p x
  let z := principalBit F G a b η (H*D) N w
  Fm.iff (le one z) (le one (integralBit F G H N w) ⋏
    dividesColumn (quotientRow F) (quotientRow G) a b η D N (pairT H w)) ⋏
    distanceBounded (fractionMean (action U g) (action V g) η D H N (actionArgs L q y) t)
      (naturalPoint z) one (pw D N * unit t)

theorem frame_projection (R S U V f g : ZB) (a b : ZT n) (π : QT n) (M H N L p q x y t : PTm n)
    (A B e h : ZT n) (hm : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hb : Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] inverse (disc a b) M e h)
    (hr : Γ ⊢[PRAAx] matrixMod R U N L p q (H*(M*M)))
    (hi : Γ ⊢[PRAAx] matrixMod S V N L p q (H*(M*M)))
    (hv : Γ ⊢[PRAAx] sameMod f g L x y (H*(M*M))) :
    Γ ⊢[PRAAx] frameLaw R S U V f g a b π M H N L p q x y t := by
  have hp := Common.one_le_mul _ _ hm hm
  have j := principal_action_mod R S U V f g a b (QT.mul a b π π) _ _ _ _ _ _ _
    (Common.one_le_mul _ _ hh hp) hr hi hv
  exact .andI (fraction_column _ _ _ _ _ _ _ _ _ hp hh (norm_square _ _ _ _ hn))
    (fraction_projection _ _ a b π M H N _ t _ A B e h hm hh hn hb hd (Common.eqb_le_one _ _) j)

/-- Compute the character sum using only digits of the three inputs. -/
def digitFrame (R S f : ZB) (a b : ZT n) (π : QT n) (M H N L p x t : PTm n) :=
  let K := H*(M*M)
  frameLaw R S (digitMatrix R) (digitMatrix S) f (digitVector f)
    a b π M H N L p (pairT K p) x (pairT K x) t

theorem digit_frame (R S f : ZB) (a b : ZT n) (π : QT n) (M H N L p x t : PTm n)
    (A B e h : ZT n) (hm : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hb : Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] inverse (disc a b) M e h) :
    Γ ⊢[PRAAx] digitFrame R S f a b π M H N L p x t := by
  have hk := Common.one_le_mul _ _ hh (Common.one_le_mul _ _ hm hm)
  exact frame_projection R S _ _ f _ a b π M H N L p _ x _ t A B e h hm hh hn hb hd
    (digit_matrix R N L p _ hk) (digit_matrix S N L p _ hk) (digit_vector f L x _ hk)

#print axioms digit_frame
#print axioms fraction_projection
#print axioms frame_projection

end LeanProofs.IPRA.Analysis.FiniteFourier
