import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanCoefficients
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeAverages

/-! # Weighted samples for the coefficient rank test

For each significant sample, read one list of rotations. At each
rotation the translated values have a common bound relative to
the sample. The sum of the absolute bounds for the other factors
is small enough to contract the squared magnitude. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianFiniteSumSquaredNorm (hasMean subst_hasMean)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalRelativeNormAlgebra (slices subst_slices twice_of_slices)
open RationalFullRankSolver (fullColumns)
open RationalInnerInverse (readerTest precision)
open RationalRowProducts (rank_of_means)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q g f t u : PTm 2}
  {Y W N M L x y w m k B T J Z H R b a D : PTm n}

def rotationControl (f P Q g t : PTm 2) (N M L x y w B T : PTm n) :=
  bounded y B T ⋎ (hasMean f N x w ⋏ slices f P Q g t N M x L y)

def rotationAt (f P Q g t u : PTm 2) (N M L x Y W m j B T : PTm n) :=
  let p := pairedPeak Y m j
  lt p m ⟶ rotationControl f P Q g t N M L (inst2 u j x)
    (pairedValue Y p j) (pairedValue W p j) B T

def rotations (f P Q g t u : PTm 2) (N M L x Y W m k B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ rotationAt f P Q g t u (Syn.shift N) (Syn.shift M)
    (Syn.shift L) (Syn.shift x) (Syn.shift Y) (Syn.shift W) (Syn.shift m) (var 0)
    (Syn.shift B) (Syn.shift T))

ipra_subst rotationControl [subst_bounded,subst_hasMean,subst_slices]
ipra_subst rotationAt [subst_pairedPeak,subst_pairedValue,subst_rotationControl,subst_inst2]
ipra_subst rotations [Syn.shift_subst,Syn.subst_shift,subst_rotationAt]

theorem mean_of_rotation (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] rotationControl f P Q g t N M L x y w B T) :
    Γ ⊢[PRAAx] meanControl f N x y w B T := by
  unfold rotationControl at h
  ipra_rcases h as small | test with [ht,hl]
  · exact .orI₁ small
  · exact .orI₂ (.andI test.andE₁ (twice_of_slices B ht hl test.andE₂))

theorem means_of_rotations (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] rotations f P Q g t u N M L x Y W m k B T) :
    Γ ⊢[PRAAx] meanTests f u N x Y W m k B T := by
  unfold meanTests
  ipra_enter [hj] with [ht,hl] using [subst_meanAt]
  have test := h.allOpen.wk.impE hj
  unfold rotationAt at test
  unfold meanAt
  ipra_enter [hp] with [test,ht,hl]
  exact mean_of_rotation ht hl (test.impE hp)

theorem rank_of_rotations (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one L)
    (reader : Γ ⊢[PRAAx] readerTest H Z J (m*two) b k a B D T)
    (tests : Γ ⊢[PRAAx] rotations f P Q g t u N M L x (samples Z J (m*two) b k)
      (residual Z J R (m*two) b k) m k B T) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  rank_of_means hn reader (means_of_rotations (precision reader) hl tests)

#print axioms mean_of_rotation
#print axioms means_of_rotations
#print axioms rank_of_rotations

end LeanProofs.IPRA.Analysis.RationalColumnPeak
