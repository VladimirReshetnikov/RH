import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourceDegree
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Comparing the measured source to the available allowance

Rank and height control the base of the source bound. Rank and
box count control its exponent. The differences contribute the
same factor on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE)
open RationalCyclicAction (bound)
open RationalSignedInteger (natCode_order natCode_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k K f h H a A : PTm n}

theorem source_bound_le (base : Γ ⊢[PRAAx] le one (sourceBase K f H))
    (hk : Γ ⊢[PRAAx] le k K) (hh : Γ ⊢[PRAAx] le h H) (ha : Γ ⊢[PRAAx] le a A) :
    Γ ⊢[PRAAx] le (sourceBound k f h a) (sourceBound K f H A) := by
  have b : Γ ⊢[PRAAx] le (sourceBase k f h) (sourceBase K f H) :=
    Common.mul_le_mul (mul_le_mul_left (num 6) hh) (pw_le_pw two (mul_le_mul_left f hk))
  have d : Γ ⊢[PRAAx] le (sourceDegree k f a) (sourceDegree K f A) :=
    Common.add_le_add (mul_le_mul_right f hk) (mul_le_mul_left f ha)
  exact le_trans (pw_le_pw _ b) (pw_le_pw_exp base (mul_le_mul_left (num 6) d))

theorem cyclic_source_le (base : Γ ⊢[PRAAx] le one (sourceBase K f H))
    (hk : Γ ⊢[PRAAx] le k K) (hh : Γ ⊢[PRAAx] le h H) (ha : Γ ⊢[PRAAx] le a A) :
    Γ ⊢[PRAAx] rationalLE (bound (natCode (sourceBound k f h a)) f)
      (bound (natCode (sourceBound K f H A)) f) :=
  multiply_monotone_right _ _ _ (natCode_nonnegative _)
    (natCode_order _ _ (source_bound_le base hk hh ha))

#print axioms source_bound_le
#print axioms cyclic_source_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
