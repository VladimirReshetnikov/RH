import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalScaledTermBound
import IPRADerivations.Core.SumOrder

/-! # Summing a constant natural upper bound at a common scale -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {N x r a : PTm n}

theorem uniform_sum_le
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (multiply (natCode (Syn.shift r)) (term F (var 0) (Syn.shift x)))
        (natCode (Syn.shift a)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (sum F N x)) (natCode (N*a)) := by
  refine rationalLE_congr (.eqRefl _) (natCode_congr (sum_const_param N a))
    (scaled_sum_le (W := var 1) ?_)
  simpa only [term,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using h

#print axioms uniform_sum_le

end LeanProofs.IPRA.Analysis.RationalClearedSums
