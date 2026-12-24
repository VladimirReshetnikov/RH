import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTwoPointBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms
import IPRADerivations.Core.BindTactic
import IPRADerivations.Core.Chain

/-! # Summing a two-point lower bound

The two indicators each contribute one copy of their common value.
Both weighted sums remain visible in the conclusion. The indices
need only lie in the summation range and may coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalTwoPointBound

open_ipra
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (add multiply multiply_guard)
open RationalFiniteSum (sum sum_monotone termwiseLE subst_term)
open RationalIntegerNormalization (integerCode)
open RationalNormalForm (wellFormed)
open RationalNaturalProducts (multiply_split_nat multiply_interchange)
open RationalSignedInteger (natCode natCode_congr)
open RationalSumAdditivity (addedSum added_term sum_additive)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def selector : PTm 2 := RationalIndicatorWeight.body (var 1)

private theorem constant_at (u C : PTm n) : inst2 (var 1 : PTm 2) u C = C := by
  simp only [inst2,Syn.subst_var,Matrix.cons_val]

private theorem selector_at (u i C : PTm n) :
    Γ ⊢[PRAAx] inst2 selector u (pairT i C) ≐ multiply (integerCode (ZT.ofNat (eqb u i))) C := by
  simpa only [selector,constant_at] using RationalIndicatorWeight.body_at (Γ := Γ) (var 1) u i C

private theorem selector_sum {N i C : PTm n} (hi : Γ ⊢[PRAAx] lt i N) (hc : Γ ⊢[PRAAx] wellFormed C) :
    Γ ⊢[PRAAx] sum selector N (pairT i C) ≐ C := by
  simpa only [selector,constant_at] using
    RationalIndicatorWeight.sum_indicator (var 1) N i C hi (by rw [constant_at]; exact hc)

/-- Sum a bound by the two weighted terms r m(u) + x g(u). -/
theorem sum_charge (m g : PTm 2) (N i j v w C r x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (hc : Γ ⊢[PRAAx] wellFormed C)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (charge (Syn.shift i) (Syn.shift j) (var 0) (Syn.shift C))
        (add (multiply (Syn.shift r) (inst2 m (var 0) (Syn.shift v)))
          (multiply (Syn.shift x) (inst2 g (var 0) (Syn.shift w)))))) :
    Γ ⊢[PRAAx] rationalLE (add C C)
      (add (multiply r (sum m N v)) (multiply x (sum g N w))) := by
  have lhs := (sum_additive (Γ := Γ) selector selector N (pairT i C) (pairT j C)).eqTrans
    (add_congr (selector_sum hi hc) (selector_sum hj hc))
  have rhs : Γ ⊢[PRAAx] addedSum (scaledBody m) (scaledBody g) N (pairT r v) (pairT x w) ≐
      add (multiply r (sum m N v)) (multiply x (sum g N w)) :=
    ipra_chain [sum_additive _ _ _ _ _,
      add_congr (sum_homogeneous m N r v) (sum_homogeneous g N x w)]
  refine rationalLE_congr lhs rhs (sum_monotone _ _ _ _ _ ?_)
  unfold termwiseLE
  ipra_bind u hu shifting [i,j,C,r,x,v,w] using [subst_rationalLE,subst_term,subst_pairT]
  exact rationalLE_congr
    ((added_term selector selector u (pairT i' C') (pairT j' C')).eqTrans
      (add_congr (selector_at u i' C') (selector_at u j' C'))).eqSymm
    ((added_term (scaledBody m) (scaledBody g) u (pairT r' v') (pairT x' w')).eqTrans
      (add_congr (scaled_term m u r' v') (scaled_term g u x' w'))).eqSymm
    (h.allOpen.wk.impE hu)

/-- For a charge of 2 r A at each index, the total bound has a common factor r. -/
theorem sum_four (m g : PTm 2) (N i j v w r x A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (charge (Syn.shift i) (Syn.shift j) (var 0)
        (multiply (natCode two) (multiply (Syn.shift r) (Syn.shift A))))
        (add (multiply (Syn.shift r) (inst2 m (var 0) (Syn.shift v)))
          (multiply (Syn.shift x) (inst2 g (var 0) (Syn.shift w)))))) :
    Γ ⊢[PRAAx] rationalLE (multiply r (multiply (natCode (num 4)) A))
      (add (multiply r (sum m N v)) (multiply x (sum g N w))) := by
  have b := sum_charge m g N i j v w (multiply (natCode two) (multiply r A)) r x
    hi hj (multiply_guard _ _) (by
      simpa only [Syn.shift,RationalArithmetic.subst_multiply,RationalSignedInteger.subst_natCode,
        InductTactics.subst_two] using h)
  refine rationalLE_congr ?_ (.eqRefl _) b
  have four : Γ ⊢[PRAAx] two + two ≐ num 4 := by ipra_lc
  exact ipra_chain [
    ← multiply_split_nat (multiply r A) two two,
    multiply_congr (natCode_congr four) (.eqRefl _), multiply_interchange _ _ _]

#print axioms sum_charge
#print axioms sum_four

end LeanProofs.IPRA.Analysis.RationalTwoPointBound
