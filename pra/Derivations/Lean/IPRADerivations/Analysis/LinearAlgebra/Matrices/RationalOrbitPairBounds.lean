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

def cutoffBound (U F L : PTm 2) (G H A N m s K y w R x b I : PTm n) :=
  let B := pieceSum F
  let V := defectBody U B
  let u := gapData G H A m s y (sumData s K w)
  le (pw b (num 40) * LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount.total
    squares (Listing.unlisted L) N (squareData V H s N u) (Listing.data R N x))
    (scaleOf V H s N u * I)

def highMeet (a : Fibers.Family n) (C E C' E' F : PTm 2)
    (H N s v b K w k q r ρ f d z z' : PTm n) :=
  let Z := diagonalBody F
  let h := pw q f
  let u := normData q r d (pw q (succ ρ)) (pw r (succ ρ)) f (space q d z) (space r d z') h
  let Q := denominator Z N (pieceData H s K w)
  let t := pw b (k*f)
  a.test (weights Z) (threshold C E C' E') N (params Z N (pieceData H s K w)) u
    t (pw h k*v) (Q*(t*t*(N*(s*s))))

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
  refine le_congr (mul_assoc _ _ _) ?_ (Fibers.Family.bound (pw_one_le hb _) h)
  ipra_rw [← e]
  ipra_ring

def openDiagonal (C E U F L : PTm 2)
    (G H A N m s v b y K w k q ρ f d z R x : PTm n) :=
  let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
  let i := S.selected U G H A N m s b y
  let Q := denominator (diagonalBody F) N (pieceData H s K w)
  let P := multiplier S.rank b k S.fixerArg i v
  let O := diagonal F S.fixer (remainder S.closed) H N s K w (pairT i S.fixerArg) S.testArg
  (lt (size (radix (pw q ρ)) f i) f ⟶
    le (pw b (num 4)*(P*O)) ((pw b (num 4)+one)*(Q*(N*(s*s)))))

def remainingWith (cut : Fm PTm n) (C E U F L : PTm 2)
    (G H A N m s v b y K w k q ρ f d z R x : PTm n) :=
  firstZeros C E L q d f z R N x ⋏ cut ⋏
    openDiagonal C E U F L G H A N m s v b y K w k q ρ f d z R x

def remaining (C E U F L : PTm 2)
    (G H A N m s v b y K w k q ρ f d z R x I : PTm n) :=
  remainingWith (cutoffBound U F L G H A N m s K y w R x b I)
    C E U F L G H A N m s v b y K w k q ρ f d z R x

theorem remaining_of_cutoff {C E U F L : PTm 2}
    {G H A N m s v b y K w k q ρ f d z R x I : PTm n} {cut : Fm PTm n}
    (checks : Γ ⊢[PRAAx] remainingWith cut C E U F L G H A N m s v b y K w k q ρ f d z R x)
    (transfer : (Γ ⊢[PRAAx] cut) → (Γ ⊢[PRAAx] cutoffBound U F L G H A N m s K y w R x b I)) :
    Γ ⊢[PRAAx] remaining C E U F L G H A N m s v b y K w k q ρ f d z R x I :=
  .andI checks.andE₁ (.andI (transfer checks.andE₂.andE₁) checks.andE₂.andE₂)

theorem common_of_pairs {a c : Fibers.Family n} {C E C' E' U F L : PTm 2}
    {G H A N m s v b y K w k q r ρ f d z z' R x I : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] remaining C E U F L G H A N m s v b y K w k q ρ f d z R x I)
    (err :
      let Z := errorBody (crossError (pieceSum F) F)
      let u := pairT K (errorData H H s (sumData s K w) w)
      let t := pw b (k*f)
      Γ ⊢[PRAAx] a.test (weights Z) (Listing.unlisted L) N (params Z N u) (Listing.data R N x)
        t t (denominator Z N u * I))
    (high : Γ ⊢[PRAAx] highMeet c C E C' E' F H N s v b K w k q r ρ f d z z') :
    Γ ⊢[PRAAx] commonBounds C E C' E' U F L G H A N m s v b y K w k q r ρ f d z z' R x I := by
  unfold remaining remainingWith at h
  ipra_rcases h as ⟨zeros,cut,partialBound⟩
  exact .andI zeros (.andI (.andI (Fibers.Family.bound (pw_one_le hb _) err) cut)
    (.andI (above_of_highMeet hb high) partialBound))

#print axioms above_of_highMeet
#print axioms remaining_of_cutoff
#print axioms common_of_pairs

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
