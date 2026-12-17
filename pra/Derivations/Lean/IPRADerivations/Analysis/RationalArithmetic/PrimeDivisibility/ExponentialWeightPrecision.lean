import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightShift

/-! # The scalar residue and the exponential weights at two precisions

`scalarResidue p k x` is the residue modulo `p^k` of a rational `x` that is
integral at `p`. For `j ≤ k` the residue modulo `p^k` reduces modulo `p^j` to
the residue modulo `p^j` (`scalar_residue_precision`): both agree with `x`
to precision `j`.

The weight `weight p k d m` is the residue of `p^d / (p^m m!)`, so the weights
at two precisions are congruent modulo the smaller power
(`weight_precision`). A cleared series computed at precision `k` therefore
reduces to the one computed at precision `j`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.ExponentialScalar

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open RationalPrimeDivisibility
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The residue modulo `p^k` of an integral rational reduces to its residue modulo `p^j`, `j ≤ k`. -/
theorem scalar_residue_precision (p j k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hjk : Γ ⊢[PRAAx] le j k) (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] rem (scalarResidue p k x) (pw p j) ≐ rem (scalarResidue p j x) (pw p j) := by
  have big := sDivisible_mono hp hjk (scalar_residue p k x hp hx)
  have small := scalar_residue p j x hp hx
  exact residues hp (q_agree_embed hp (agree_chain hp (reverse_agreement hp big) small))

/-- The exponential weights at precisions `j ≤ k` are congruent modulo `p^j`. -/
theorem weight_precision (p j k d m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hjk : Γ ⊢[PRAAx] le j k) (hm : Γ ⊢[PRAAx] le (m+m) d) :
    Γ ⊢[PRAAx] rem (weight p k d m) (pw p j) ≐ rem (weight p j d m) (pw p j) :=
  scalar_residue_precision p j k _ hp hjk (exp_ratio_integral p d m hp hm)

#print axioms scalar_residue_precision
#print axioms weight_precision

end LeanProofs.IPRA.Analysis.ExponentialScalar
