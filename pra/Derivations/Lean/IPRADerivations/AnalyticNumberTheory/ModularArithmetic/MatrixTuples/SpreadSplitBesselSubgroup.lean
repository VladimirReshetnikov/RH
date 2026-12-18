import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselPattern
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSubgroup

/-! # Closure of the split block samples

Together with keep_zero these rules make the retained ranks at one
modulus a subgroup. Division uses the same inverse translation as
the ambient tuple enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g h : PTm n}

theorem keep_mul (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 keep h (params q r k f) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 keep (Tuple.move false q (dimension r k) f g h) (params q r k f) ≐ zero) :=
  Tuple.Fixed.filter_mul hq hg hh (mask_pattern r k) a b

theorem keep_relative (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 keep h (params q r k f) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 keep (Tuple.move true q (dimension r k) f g h) (params q r k f) ≐ zero) :=
  Tuple.Fixed.filter_relative hq hg hh (mask_pattern r k) a b

theorem keep_inverse (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 keep (Tuple.move true q (dimension r k) f g zero) (params q r k f) ≐ zero) :=
  Tuple.Fixed.filter_inverse hq hg (mask_pattern r k) a

#print axioms keep_zero
#print axioms keep_mul
#print axioms keep_relative
#print axioms keep_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
