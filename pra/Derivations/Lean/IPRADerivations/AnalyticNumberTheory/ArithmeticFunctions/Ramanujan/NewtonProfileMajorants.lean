import IPRADerivations.Algebra.FiniteAlgebra.CyclicSquareBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileWeights

/-! # Pointwise majorants for the two profiles

For odd degree the test is itself an adjoint square. For even degree
the sum of the two shifted terms bounds the mixed term in both
directions by the squares for J plus or minus its dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclicRing (ofVector of_times of_add of_dilate of_congr of_skewMoment times subst_times
  dilation adjoint adjoint_dilation bounds_of_squares)
open RationalArgmin (rationalLE)
open RationalArithmetic (negative)
open RationalOrderLaws (self_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N u : PTm n}

theorem profile_square (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    CyclicRing.IsSquare hn (ofVector Γ N (profile N j)) := by
  rw [profile,of_skewMoment _ _ _ hn]
  exact .adjoint_mul hn _

theorem oddWeight_square (hn : Γ ⊢[PRAAx] le two N) :
    CyclicRing.IsSquare hn (ofVector Γ N (oddWeight N)) := by
  have e : ofVector Γ N (oddWeight N) = 4 * ofVector Γ N (profile N zero) ^ 2 := by
    rw [oddWeight,of_add,profile_next zero hn,of_congr Γ N (profile_zero hn)]
    ring
  rw [e]
  exact (profile_square zero hn).four_square

def evenInput (N j : PTm n) := times N (skew N) (profile N j)
ipra_subst evenInput [subst_times,subst_skew,subst_profile]

def evenMajorant (N u j : PTm n) :=
  rationalAdd N (times N (profile N one) (dilate N u (profile N j)))
    (times N (profile N zero) (dilate N u (profile N (succ j))))
ipra_subst evenMajorant [subst_rationalAdd,subst_times,subst_profile,subst_dilate]

theorem odd_bounds (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) (hu : Γ ⊢[PRAAx] gcd u N ≐ one) :
    let L := entry (times N (oddWeight N) (dilate N u (profile N j))) zero
    Γ ⊢[PRAAx] rationalLE (negative L) L ⋏ rationalLE L L :=
  self_bounds ((oddWeight_square hn).mul_vector
    ((profile_square j hn).dilate_vector hu)).nonnegative

theorem even_bounds (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) (hu : Γ ⊢[PRAAx] gcd u N ≐ one) :
    let M := entry (evenMajorant N u j) zero
    let L := entry (times N (evenWeight N) (dilate N u (evenInput N j))) zero
    Γ ⊢[PRAAx] rationalLE (negative M) L ⋏ rationalLE L M := by
  have hk : adjoint hn (dilation hn hu (ofVector Γ N (skew N))) =
      -dilation hn hu (ofVector Γ N (skew N)) := by
    rw [adjoint_dilation,skew_adjoint hn,map_neg]
  have p := (profile_square zero hn).skew_pair ((profile_square j hn).dilate hu)
    (skew_adjoint hn) hk
  apply bounds_of_squares (hd := hn) <;>
    simp only [evenMajorant,evenInput,of_add,of_times,of_evenWeight,of_dilate _ hn hu,
      profile_skew zero hn,profile_skew j hn,map_mul,map_neg,map_pow]
  · exact p.1
  · exact p.2

#print axioms profile_square
#print axioms oddWeight_square
#print axioms odd_bounds
#print axioms even_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
