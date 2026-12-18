import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComplementValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimePowerOrbit

/-! # A quantitative gap for p-power roots of unity

Let U be integral at p, put s = p^e and suppose the p-term orbit
sum of U^s vanishes. The normalized valuation of det(I−U) lies
between 1/(ps) and 1/s. The upper bound tends to zero independently
of the matrix dimension. Both estimates are stated without division.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power power_integral orbitSum primitive primitive_integral
  commutes commute_difference commute_mul commute_primitive commute_sum commute_power flip
  difference_integral)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p s : PTm n}

theorem orbit_complement_commutes (U m s p : PTm n) :
    Γ ⊢[PRAAx] commutes (δ U m) (orbitFactor U m s p) m := by
  have c : Γ ⊢[PRAAx] commutes (δ U m) U m :=
    flip (commute_difference (matEq_refl _ _ _))
  exact commute_mul (commute_sum _ c) (commute_primitive _ (commute_power _ c))

theorem gap_upper (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m) (hs : Γ ⊢[PRAAx] s ≐ succ (pred s))
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m s) m p) (zeroMat m m) m m)
    (pref : Γ ⊢[PRAAx] sameMod p (orbitSum U m s) (power (δ U m) m (pred s)) m m) :
    Γ ⊢[PRAAx] nonzero (determinant (δ U m) m) ⋏
      zle (ZT.ofNat s * value p (determinant (δ U m) m)) (ZT.ofNat m) := by
  have a := primitive_integral _ _ _ p hp (power_integral _ _ _ s hp u)
  have d := difference_integral _ _ _ hp u
  have f := same_mul hp (power_integral _ _ _ _ hp d) a pref (same_of_equal hp (matEq_refl _ _ _))
  ipra_rw [hs] using [zle,ZT.subst_mul,ZT.subst_ofNat]
  exact complement_valuation hp d (integral_complement _ hp u) a
    (orbit_complement_commutes _ _ _ _) (prime_complement sum) f

theorem prime_power_gap (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] prefixAt p m) (u : Γ ⊢[PRAAx] integralRect p U m m)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant (δ U m) m) ⋏
      zle (ZT.ofNat m) (ZT.ofNat (p*pw p e) * value p (determinant (δ U m) m)) ⋏
      zle (ZT.ofNat (pw p e) * value p (determinant (δ U m) m)) (ZT.ofNat m) := by
  have hi := gap_upper hp u (Common.pos_pw (Common.pos_of_two_le hp.andE₁) e) sum
    (prefix_iterate e hp f u)
  have lo := determinant_power_floor hp hi.andE₁
    (bound_of_orbit e hp (prefix_frobenius hp f) u sum)
  refine .andI hi.andE₁ (.andI ?_ hi.andE₂)
  ipra_zle zsl lo

#print axioms orbit_complement_commutes
#print axioms gap_upper
#print axioms prime_power_gap

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
