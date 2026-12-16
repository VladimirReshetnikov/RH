import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPairBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalComputedPairTests

/-! # Orbit bounds from two collections of local matrix estimates

The two tests use the same matrix terms and grouping. Their input sets
and pair programs may differ. Neither test needs the denominator of the
matrix sum as an explicit input. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open Slots (space threshold normData)
open RationalMatrixFamilies
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem common_of_estimates {a c : PairData} {C E C' E' U tag X L : PTm 2}
    {G H A N m s v b y K k q r ρ f d z z' R x I B J J' D P W u u' l w : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (cover : Γ ⊢[PRAAx] allLabels tag N B K l)
    (h : Γ ⊢[PRAAx] remaining C E U (byOutput tag X) L G H A N m s v b y K
      (groupData B s l w) k q ρ f d z R x I)
    (err : Γ ⊢[PRAAx] a.estimates true tag X (Listing.unlisted L) H s B N K J D P W
      (pw b (k*f)) u l w (Listing.data R N x) (pw b (k*f)) I)
    (high :
      let t := pw b (k*f)
      let h := pw q f
      let p := normData q r d (pw q (succ ρ)) (pw r (succ ρ)) f (space q d z) (space r d z') h
      Γ ⊢[PRAAx] c.estimates false tag X (threshold C E C' E') H s B N K J' D P W
        t u' l w p (pw h k*v) (t*t*(N*(s*s)))) :
    Γ ⊢[PRAAx] commonBounds C E C' E' U (byOutput tag X) L G H A N m s v b y K
      (groupData B s l w) k q r ρ f d z z' R x I := by
  have mixed := PairData.mixed_test hs hp cover err
  have squares := PairData.squares_test hs hp high
  exact common_of_pairs hb h mixed squares

#print axioms common_of_estimates

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
