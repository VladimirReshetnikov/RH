import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialExpansion
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicScaleReduction

/-! # Unit dilations at 1 and −1

Dilation by 1 fixes a cyclic vector in the quotient, and dilation by
−1 induces the adjoint. Multiplication gives canonical packed outputs,
so the corresponding product identities hold on the codes themselves. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne negative_minus_multiply)
open LeanProofs.IPRA.Analysis.RationalArithmetic (negative)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_small)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N Y : PTm n}

theorem of_dilate_one (Y : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (dilate N one Y) = ofVector Γ N Y := by
  refine of_entries ?_
  ipra_bind i hi with [hn] shifting [N,Y] using [subst_dilate]
  have e := (congrAp2 remF (one_mul i) (.eqRefl N')).eqTrans (rem_small hn hi)
  exact (dilate_at one Y' hi).eqTrans (entry_congr (.eqRefl Y') e)

theorem of_dilate_minus_one (Y : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (dilate N (monus N one) Y) = adjoint hn (ofVector Γ N Y) := rfl

theorem dilate_at_one (A Y : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] times N A (dilate N one Y) ≐ times N A Y :=
  product_eq Γ N (congrArg (ofVector Γ N A * ·) (of_dilate_one Y hn))

theorem dilate_at_minus_one (A : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h : adjoint hn (ofVector Γ N Y) = ofVector Γ N Y) :
    Γ ⊢[PRAAx] times N A (dilate N (monus N one) Y) ≐ times N A Y :=
  product_eq Γ N (congrArg (ofVector Γ N A * ·) ((of_dilate_minus_one Y hn).trans h))

theorem dilate_at_minus_one_skew (A : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h : adjoint hn (ofVector Γ N Y) = -ofVector Γ N Y) :
    Γ ⊢[PRAAx] times N A (dilate N (monus N one) Y) ≐
      rationalScale N minusOne (times N A Y) := by
  refine of_exact Γ N (reduce_product _ _ _ _) (reduce_scale _ _ _) ?_
  rw [of_times,of_dilate_minus_one _ hn,h,of_neg,of_times,_root_.mul_neg]

theorem dilate_at_minus_one_skew_zero (A : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h : adjoint hn (ofVector Γ N Y) = -ofVector Γ N Y) :
    Γ ⊢[PRAAx] entry (times N A (dilate N (monus N one) Y)) zero ≐
      negative (entry (times N A Y) zero) :=
  ipra_chain [entry_congr (dilate_at_minus_one_skew A hn h) (.eqRefl zero),
    rational_scale_at N minusOne (times N A Y) zero (le_trans Common.one_le_two hn),
    ← negative_minus_multiply _]

#print axioms of_dilate_one
#print axioms of_dilate_minus_one
#print axioms dilate_at_one
#print axioms dilate_at_minus_one
#print axioms dilate_at_minus_one_skew
#print axioms dilate_at_minus_one_skew_zero

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
