import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullPairTests

/-! # Paying for a grouped Gaussian moment by rational pair scans

Use a common labeling of the original terms for the real and
imaginary entries. The two sets of denominators and the two scans
can be different. The two coordinate budgets add. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalFiniteSum (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y : PTm 2} {s N M K x y A B : PTm n}

namespace RationalClearedSums

theorem pair_of_budgets {C : PTm n} (a : Γ ⊢[PRAAx] le (A*weightSum X M x) (denominator X M x*B))
    (b : Γ ⊢[PRAAx] le (A*weightSum Y M y) (denominator Y M y*C)) :
    Γ ⊢[PRAAx] pairBound X Y M x y A (B+C) := by
  unfold pairBound pairWeight
  exact le_congr (by ipra_ring) (by ipra_ring)
    (Common.add_le_add (mul_le_mul_left (denominator Y M y) a) (mul_le_mul_left (denominator X M x) b))

theorem pair_of_bounds (a : Γ ⊢[PRAAx] le (A*weightSum X M x) (denominator X M x*B))
    (b : Γ ⊢[PRAAx] le (A*weightSum Y M y) (denominator Y M y*B)) :
    Γ ⊢[PRAAx] pairBound X Y M x y A (two*B) := by
  unfold pairBound
  exact le_congr (.eqRefl _) (by ipra_ring) (pair_of_budgets a b)

#print axioms pair_of_budgets

end RationalClearedSums

namespace GaussianMatrixEnergy

open RationalClearedSums (pair_of_bounds)
open RationalMatrixFamilies.PairData
open RationalMatrixFamilies (byOutput groupData allLabels)

variable {u v : Scan n} {tag : PTm 2} {z : PTm n}

theorem diagonal_scans (a : Γ ⊢[PRAAx] u.full false tag X s N M K z x A B)
    (b : Γ ⊢[PRAAx] v.full false tag Y s N M K z y A B) :
    Γ ⊢[PRAAx] diagonalWeights (byOutput tag X) (byOutput tag Y) M s K
      (groupData N s z x) (groupData N s z y) A (two*B) :=
  pair_of_bounds (Scan.diagonal a) (Scan.diagonal b)

theorem mixed_scans (cover : Γ ⊢[PRAAx] allLabels tag M N K z)
    (a : Γ ⊢[PRAAx] u.full true tag X s N M K z x A B)
    (b : Γ ⊢[PRAAx] v.full true tag Y s N M K z y A B) :
    Γ ⊢[PRAAx] mixedWeights (byOutput tag X) (byOutput tag Y) M s K
      (groupData N s z x) (groupData N s z y) A (two*B) :=
  pair_of_bounds (Scan.mixed cover a) (Scan.mixed cover b)

#print axioms diagonal_scans
#print axioms mixed_scans

end GaussianMatrixEnergy

end LeanProofs.IPRA.Analysis
