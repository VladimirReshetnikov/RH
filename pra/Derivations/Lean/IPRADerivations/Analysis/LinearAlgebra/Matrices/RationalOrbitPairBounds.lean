import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCommonBounds
import IPRADerivations.Combinatorics.WeightedTests.SpreadFiberFamily

/-! # Two weighted families for the common orbit estimates

Use one family to dominate the mixed terms off the exceptional list
and one for the diagonal above the meet threshold. The cutoff defect
and the open diagonal remain separate. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open Slots (radix size space threshold normData)
open RationalMatrixFamilies
open RationalMatrixAverages (defectBody)
open RationalClearedSums (weights params)
open RationalFiniteSum (denominator)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offList (a : Fibers.Family n) (U F L : PTm 2) (G H A N m s K y w R x b I t : PTm n) :=
  let B := pieceSum F
  let r := sumData s K w
  let Z := errorBody (crossError B F)
  let e := pairT K (errorData H H s r w)
  let V := defectBody U B
  let u := gapData G H A m s y r
  let g := Listing.unlisted L
  let p := Listing.data R N x
  a.test (weights Z) g N (params Z N e) p t t (denominator Z N e * I) ⋏
    le (pw b (num 40) * LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount.total
      squares g N (squareData V H s N u) p) (scaleOf V H s N u * I)

def highMeet (a : Fibers.Family n) (C E C' E' F : PTm 2)
    (H N s v b K w k q r ρ f d z z' : PTm n) :=
  let Z := diagonalBody F
  let h := pw q f
  let u := normData q r d (pw q (succ ρ)) (pw r (succ ρ)) f (space q d z) (space r d z') h
  let Q := denominator Z N (pieceData H s K w)
  let t := pw b (k*f)
  a.test (weights Z) (threshold C E C' E') N (params Z N (pieceData H s K w)) u
    t (pw h k*v) (t*t*(Q*(N*(s*s))))

theorem above_of_highMeet {a : Fibers.Family n} {C E C' E' F : PTm 2}
    {H N s v b K w k q r ρ f d z z' : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] highMeet a C E C' E' F H N s v b K w k q r ρ f d z z') :
    let Q := denominator (diagonalBody F) N (pieceData H s K w)
    Γ ⊢[PRAAx] le (pw (pw q f) k*(v*above C E C' E' F H N s K w q r ρ f d z z' (pw q f)))
      (pw (pw b (two*f)) k*(Q*(N*(s*s)))) := by
  intro Q
  have e : Γ ⊢[PRAAx] pw b (k*f)*pw b (k*f) ≐ pw (pw b (two*f)) k := by ipra_pow_eq
  unfold highMeet at h
  exact le_congr (mul_assoc _ _ _) (congrMul e (.eqRefl _)) (Fibers.Family.bound (pw_one_le hb _) h)

def pairBounds (a c : Fibers.Family n) (C E C' E' U F L : PTm 2)
    (G H A N m s v b y K w k q r ρ f d z z' R x I : PTm n) :=
  let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
  let i := S.selected U G H A N m s b y
  let Q := denominator (diagonalBody F) N (pieceData H s K w)
  let P := multiplier S.rank b k S.fixerArg i v
  let O := diagonal F S.fixer (remainder S.closed) H N s K w (pairT i S.fixerArg) S.testArg
  firstZeros C E L q d f z R N x ⋏
  offList a U F L G H A N m s K y w R x b I (pw b (k*f)) ⋏
  highMeet c C E C' E' F H N s v b K w k q r ρ f d z z' ⋏
  (lt (size (radix (pw q ρ)) f i) f ⟶
    le (pw b (num 4)*(P*O)) ((pw b (num 4)+one)*(Q*(N*(s*s)))))

theorem common_of_pairs {a c : Fibers.Family n} {C E C' E' U F L : PTm 2}
    {G H A N m s v b y K w k q r ρ f d z z' R x I : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] pairBounds a c C E C' E' U F L G H A N m s v b y K w k q r ρ f d z z' R x I) :
    Γ ⊢[PRAAx] commonBounds C E C' E' U F L G H A N m s v b y K w k q r ρ f d z z' R x I := by
  unfold pairBounds at h
  ipra_rcases h as ⟨zeros,err,high,partialBound⟩
  unfold offList at err
  exact .andI zeros (.andI (.andI (Fibers.Family.bound (pw_one_le hb _) err.andE₁) err.andE₂)
    (.andI (above_of_highMeet hb high) partialBound))

#print axioms above_of_highMeet
#print axioms common_of_pairs

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
