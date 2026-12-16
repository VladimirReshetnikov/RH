import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCoordinateTests

/-! # Split the moment obligations at the rank of the maximizing assignment -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
open Assignment (matrices matrixLaws tests_of_matrices)
open RationalMatrixFamilies (diagonalBody pieceData)
open RationalFiniteSum (denominator)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rankMoments (T : OrbitTests n) (U X : PTm 2) (G H A N m s v b y K x I q ρ f : PTm n) :=
  let i := T.selected U G H A N m s b y
  let P := multiplier T.rank b T.level T.fixerArg i v
  let z := pairT i T.fixerArg
  let Q := denominator (diagonalBody X) N (pieceData H s K x)
  let C := diagonal X T.fixer (remainder T.scalar) H N s K x z T.testArg
  let r := size (radix (pw q ρ)) f i
  (r ≐ f ⟶ le (pw (pw q f) T.level*(v*C)) (pw (pw b (two*f)) T.level*(Q*(N*(s*s)))) ⋏
    residualTests U X T.fixer (remainder T.scalar) G H A N m s K y
      x z T.testArg b I (T.level*f)) ⋏
  (lt r f ⟶ pieceTests U X T.fixer (remainder T.closed) G H A N m s K y
    x z T.testArg P b (pw b (num 4)) (pw b (num 4)+one) I (T.level*f))

def rankCases (T : OrbitTests n) (U X : PTm 2) (G H A N m s v b y K x I q ρ f : PTm n)
    (terminal : Fm PTm n) :=
  let i := T.selected U G H A N m s b y
  (size (radix (pw q ρ)) f i ≐ f ⟶ terminal) ⋏ T.rankMoments U X G H A N m s v b y K x I q ρ f

theorem cases_of_matrices {T : OrbitTests n} {U inv F C D : PTm 2}
    {G H A N m s v b y u K x I q ρ f z t : PTm n} {terminal : Fm PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le ρ T.dimension)
    (act : Γ ⊢[PRAAx] matrixLaws inv C D N q T.dimension f u (space q T.dimension z)) :
    let B := matrices C D
    let w := state q T.dimension (pw q ρ) (space q T.dimension z)
    let S := T.assigned B U G H A N m s b y q ρ f w t
    (Γ ⊢[PRAAx] (S.screened B.tests readCount).rankCases U F G H A N m s v b y K x I q ρ f terminal) →
    (Γ ⊢[PRAAx] T.assignmentCases B U inv F G H A N m s v b y u K x I q ρ f w t terminal) := by
  intro B w S cases
  let i := S.selected U G H A N m s b y
  ipra_rcases lt_or_eq_of_le (size_le (radix (pw q ρ)) f i) as small | full with [hq,hd,act,cases]
  · exact .orI₂ (.andI (cases.andE₂.andE₂.impE small) (tests_of_matrices _ hq hd act small))
  · exact .orI₁ (.andI (cases.andE₁.impE full) (cases.andE₂.andE₁.impE full))

#print axioms cases_of_matrices

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
