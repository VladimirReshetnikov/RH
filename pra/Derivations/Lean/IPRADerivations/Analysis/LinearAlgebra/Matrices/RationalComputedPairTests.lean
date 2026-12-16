import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairSelection

/-! # Verify the diagonal and mixed tests with computed pair weights

The input estimates and counts are independent of the denominator
chosen to represent the sum of matrix pieces. Compute that denominator
only when constructing the weighted family. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalClearedSums (weights params)
open RationalFiniteSum (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PairData} {tag X g : PTm 2} {H s N M K J D P L t x z y v A C : PTm n}

def estimates (p : PairData) (mixed : Bool) (tag X g : PTm 2)
    (H s N M K J D P L t x z y v A C : PTm n) :=
  p.rates.bounds p.label p.out J M D P L t x A C ⋏
  p.selection mixed tag X g H s N M K J P t x z y v

theorem squares_test (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] p.estimates false tag X g H s N M K J D P L t x z y v A C) :
    let Z := diagonalBody (byOutput tag X)
    let u := pieceData H s K (groupData N s z y)
    let Q := denominator Z M u
    Γ ⊢[PRAAx] (p.rates.family p.label p.out J D P L Q t x).test (weights Z) g M (params Z M u) v
      t A (Q * C) := by
  intro Z u Q
  have alloc := allocations_of_selection hs hp Q D L h.andE₂
  have dom := squares_dominate (p.rates.family p.label p.out J D P L Q t x) (tag := tag) (X := X) hs hp alloc
  dsimp only [Fibers.Rates.family] at dom
  exact Fibers.Rates.test h.andE₁ dom

theorem mixed_test (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (cover : Γ ⊢[PRAAx] allLabels tag M N K z)
    (h : Γ ⊢[PRAAx] p.estimates true tag X g H s N M K J D P L t x z y v A C) :
    let F := byOutput tag X
    let Z := errorBody (crossError (pieceSum F) F)
    let w := groupData N s z y
    let u := pairT K (errorData H H s (sumData s K w) w)
    let Q := denominator Z M u
    Γ ⊢[PRAAx] (p.rates.family p.label p.out J D P L Q t x).test (weights Z) g M (params Z M u) v
      t A (Q * C) := by
  intro F Z w u Q
  have alloc := allocations_of_selection hs hp Q D L h.andE₂
  have dom := mixed_dominate (p.rates.family p.label p.out J D P L Q t x) (tag := tag) (X := X) cover alloc
  dsimp only [Fibers.Rates.family] at dom
  exact Fibers.Rates.test h.andE₁ dom

#print axioms squares_test
#print axioms mixed_test

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
