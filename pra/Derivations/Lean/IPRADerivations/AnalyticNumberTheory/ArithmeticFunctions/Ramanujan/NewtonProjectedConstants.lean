import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedRecurrence
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedTrace

/-! # The first three odd-indexed projected Newton constants

The signed scale cancels the normalization of each Newton coefficient.
Move this scale inside the cyclic product to recover the integer trace
at the next degree. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (integerCode subst_integerCode integerCode_congr)
open RationalSignedInteger (natCode normalize_one code_mul)
open Ramanujan (rationalProjector)
open Ramanujan.TraceColumns (integers subst_integers integers_at betaBody beta_at)
open JordanTotient (jordan)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i : PTm n}

def scale (N m : PTm n) := integerCode (-(ZT.ofNat (denominator N m)))
ipra_subst scale [subst_integerCode,ZT.subst_neg,ZT.subst_ofNat,subst_denominator]

theorem clear_signed (m a : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (scale N m) (value N m a) ≐ integerCode (beta N (succ m) a) := by
  have factor : Γ ⊢[PRAAx] multiply (integerCode (-ZT.ofNat one)) (natCode (denominator N m)) ≐
      scale N m := by
    refine ipra_chain [multiply_congr (.eqRefl _) (normalize_one (ZT.ofNat (denominator N m))),
      code_mul _ _, integerCode_congr ?_]
    ipra_lc
  refine ipra_chain [multiply_congr factor.eqSymm (.eqRefl _), multiply_associative _ _ _,
    multiply_congr (.eqRefl _) (clear m a hn), code_mul _ _, integerCode_congr ?_]
  ipra_lc

private theorem scaled_at (m : ℕ) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rationalScale N (scale N (num m)) (vector N (num m))) i ≐
      entry (integers (betaBody (m+1)) N) i := by
  have hn := le_trans (Common.one_le_succ i) hi
  have read := integers_at (betaBody (m+1)) hi
  rw [beta_at] at read
  exact ipra_chain [rational_scale_at _ _ _ _ hi, multiply_congr (.eqRefl _) (vector_at _ hi),
    clear_signed (num m) i hn, ← read]

theorem projected_constant (m : ℕ) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (scale N (num m)) (entry (projected N (num m)) zero) ≐
      Ramanujan.TraceColumns.constant (m+1) N := by
  let E := rationalProjector N
  let Y := integers (betaBody (m+1)) N
  refine ipra_chain [
    multiply_congr (.eqRefl _) (rational_product_at (cyclicTensor N) N E (vector N (num m)) zero hn),
    ← rational_coordinate_scale_right _ _ _ _ _ _,
    rational_coordinate_congr_right _ _ _ _ (integers (betaBody (m+1)) N) zero ?_,
    ← rational_product_at (cyclicTensor N) N E Y zero hn,
    entry_congr (cyclic_product_comm N E Y) (.eqRefl zero)]
  ipra_enter [hi] using [subst_rationalScale,subst_scale,subst_vector,subst_integers,PTm.subst_num]
  exact scaled_at m hi

theorem projected_constant_one (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (scale N one) (entry (projected N one) zero) ≐
      integerCode (ZT.ofNat (jordan 2 N)) :=
  (projected_constant 1 hn).eqTrans (Ramanujan.TraceColumns.constant_two hn)

theorem projected_constant_three (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (scale N (num 3)) (entry (projected N (num 3)) zero) ≐
      integerCode (-ZT.ofNat (num 4) * ZT.ofNat (jordan 4 N)) :=
  (projected_constant 3 hn).eqTrans (Ramanujan.TraceColumns.constant_four hn)

theorem projected_constant_five (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (scale N (num 5)) (entry (projected N (num 5)) zero) ≐
      integerCode (ZT.ofNat (num 120) * ZT.ofNat (jordan 6 N)) :=
  (projected_constant 5 hn).eqTrans (Ramanujan.TraceColumns.constant_six hn)

#print axioms subst_scale
#print axioms clear_signed
#print axioms projected_constant
#print axioms projected_constant_one
#print axioms projected_constant_three
#print axioms projected_constant_five

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
