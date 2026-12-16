import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPrograms
import IPRADerivations.Combinatorics.WeightedTests.SpreadMeetThreshold

/-! # Bound the terminal diagonal by the sum over a norm threshold

The right side is independent of the maximizing assignment, exceptional
list and choice of representatives. Both boxes allow one more coordinate
than the labels in the assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
  (radix size space threshold normData portion_le_threshold)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open RationalMatrixFamilies (diagonalBody pieceData)
open RationalClearedSums (weights params)
open RationalFiniteSum (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def above (C E C' E' F : PTm 2) (H N s K w q r ρ f d z z' t : PTm n) :=
  let Z := diagonalBody F
  let a := normData q r d (pw q (succ ρ)) (pw r (succ ρ)) f (space q d z) (space r d z') t
  total (weights Z) (threshold C E C' E') N (params Z N (pieceData H s K w)) a

theorem diagonal_le_above (C E C' E' U F L : PTm 2)
    (G H A N m s b y K w k ρ f d z z' R x : PTm n) {q r : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r) :
    let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
    let i := S.selected U G H A N m s b y
    (Γ ⊢[PRAAx] size (radix (pw q ρ)) f i ≐ f) →
    (Γ ⊢[PRAAx] le (diagonal F S.fixer (remainder S.scalar) H N s K w (pairT i S.fixerArg) S.testArg)
      (above C E C' E' F H N s K w q r ρ f d z z' (pw q f))) := by
  intro S i full
  exact portion_le_threshold C E C' E' (weights (diagonalBody F)) S.scalar d N
    (params (diagonalBody F) N (pieceData H s K w)) S.testArg (space q d z)
    (pw r (succ ρ)) (space r d z') hq hr (pw_one_le hq ρ) (pw_le_pw_exp hq (le_succ_self ρ)) full

theorem full_diagonal (C E C' E' U F L : PTm 2)
    (G H A N m s v b y K w k ρ f d z z' R x : PTm n) {q r : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r) :
    let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
    let i := S.selected U G H A N m s b y
    let Q := denominator (diagonalBody F) N (pieceData H s K w)
    let cap := pw (pw b (two*f)) k*(Q*(N*(s*s)))
    (Γ ⊢[PRAAx] le (pw (pw q f) k*(v*above C E C' E' F H N s K w q r ρ f d z z' (pw q f))) cap) →
    (Γ ⊢[PRAAx] size (radix (pw q ρ)) f i ≐ f) →
    (Γ ⊢[PRAAx] le (pw (pw q f) k*(v*diagonal F S.fixer (remainder S.scalar) H N s K w
      (pairT i S.fixerArg) S.testArg)) cap) := by
  intro S i Q cap h full
  exact le_trans (mul_le_mul_left _ (mul_le_mul_left v
    (diagonal_le_above C E C' E' U F L G H A N m s b y K w k ρ f d z z' R x hq hr full))) h

#print axioms diagonal_le_above
#print axioms full_diagonal

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
