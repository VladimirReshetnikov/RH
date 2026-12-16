import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkSums
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLinks

/-! # Orbit bound using a single family of pieces

The two branches evaluate different portions of the same diagonal.
Each branch supplies only its own three estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open RationalMatrixFamilies (pieceSum sumData diagonalBody pieceData)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalFiniteSum (denominator)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier empty)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withPieces (T : OrbitTests n) (X : PTm 2) (s K x : PTm n) :=
  { T with approx := pieceSum X, approxArg := sumData s K x }

def sums (T : OrbitTests n) (U inv X : PTm 2) (G H A N m s v b y u K x I t : PTm n)
    (terminal : Fm PTm n) :=
  let i := T.selected U G H A N m s b y
  let P := multiplier T.rank b T.level T.fixerArg i v
  let z := pairT i T.fixerArg
  (terminal ⋏ pieceTests U X T.fixer (remainder T.scalar) G H A N m s K y
    x z T.testArg P b (num 8) one I t) ⋎
  (pieceTests U X T.fixer (remainder T.closed) G H A N m s K y
    x z T.testArg P b (pw b (num 4)) (pw b (num 4)+one) I t ⋏
    minorData inv T.fixer T.coset T.rank T.vectorChild T.dualChild T.pairing T.vector T.dual
      T.kernel T.bad T.closed T.lastIndex N T.cosetCount b T.level T.fieldSize T.minorCount
      T.dimension u T.fixerArg i T.testArg)

theorem of_sums {T : OrbitTests n} {U inv X : PTm 2} {G H A N m s v b y u K x I t : PTm n}
    {terminal : Fm PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le two b)
    (ht : Γ ⊢[PRAAx] le (num 40) t)
    (size : Γ ⊢[PRAAx] le (multiplier T.rank b T.level T.fixerArg
      (T.selected U G H A N m s b y) v*I) (N*(s*s)))
    (start : Γ ⊢[PRAAx] empty T.fixer N T.fixerArg)
    (price : Γ ⊢[PRAAx] terminal ⟶ T.scalarCount N s v b (T.selected U G H A N m s b y))
    (cases : Γ ⊢[PRAAx] T.sums U inv X G H A N m s v b y u K x I t terminal) :
    Γ ⊢[PRAAx] (T.withPieces X s K x).check U inv G H A N m s v b y u := by
  let C := fun h => diagonal X T.fixer (remainder h) H N s K x
    (pairT (T.selected U G H A N m s b y) T.fixerArg) T.testArg
  let Q := denominator (diagonalBody X) N (pieceData H s K x)
  refine cases.orE ?_ ?_
  · refine of_links (C := C T.scalar) (Q := Q) hb.wk ht.wk size.wk start.wk price.wk ?_
    exact .orI₁ (.andI Prf.hyp0.andE₁ (moments_of_sums hs.wk hp.wk Prf.hyp0.andE₂))
  · refine of_links (C := C T.closed) (Q := Q) hb.wk ht.wk size.wk start.wk price.wk ?_
    exact .orI₂ (.andI (moments_of_sums hs.wk hp.wk Prf.hyp0.andE₁) Prf.hyp0.andE₂)

#print axioms of_sums

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
