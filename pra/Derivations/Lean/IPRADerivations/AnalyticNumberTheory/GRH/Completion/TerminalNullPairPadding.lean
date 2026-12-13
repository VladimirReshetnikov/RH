import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairRow

/-! Each original rational entry equals the corresponding unreduced
integer divided by the product of the original denominators. Padding
both rows at invalid tuples preserves this exact representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf
  rowDenominator rowDenominator_positive subst_rowDenominator)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalArithmetic (represents subst_represents multiply subst_multiply)
open RationalRepresentations (represents_multiply)
open RationalFiniteSum (sum subst_sum)
open RationalSignedCommonDenominator (sum_represents represented_normalize)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_represents_cleared (R m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] represents (entry R i) (numeratorOf (entry (clearRow R m) i)) (rowDenominator R m) := by
  have h := clear_represents R m i hi
  unfold represents at h
  ipra_rw [clear_denominator R m i hi] at h using [subst_numeratorOf]
  exact ZT.derive (ZT.toZ_eq h).symm

private theorem zero_padding (W : PTm n) :
    let z : PTm n := pairT (pairT zero zero) zero
    Γ ⊢[PRAAx] represents z (numeratorOf z) W := by
  intro z
  have p : Γ ⊢[PRAAx] (numeratorOf z).pos ≐ zero :=
    (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have m : Γ ⊢[PRAAx] (numeratorOf z).neg ≐ zero :=
    (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have h : ZT.toZ Γ (numeratorOf z) = 0 := by
    unfold ZT.toZ
    rw [natEq p,natEq m,sub_self]
  apply ZT.derive
  simp only [ZT.toZ_mul,h]
  ring

theorem padded_represents (Q D X R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw D Q)) :
    Γ ⊢[PRAAx] represents (entry (padded Q D X R) i)
      (numeratorOf (entry (clearedWords Q D X R) i)) (rowDenominator R (pw D Q)) := by
  unfold clearedWords
  ipra_rw [padded_code_at Q D X R i hi,padded_code_at Q D X (clearRow R (pw D Q)) i hi]
    using [subst_represents,subst_numeratorOf]
  unfold paddedCode
  ipra_cases (eq_or_ne (firstBadSite Q D X i) Q) as [ok,bad] with [hi]
  · ipra_rw [sel_one (eqb_of_eq ok),sel_one (eqb_of_eq ok)] using [subst_represents,subst_numeratorOf]
    exact row_represents_cleared R _ i hi
  · ipra_rw [sel_zero (eqb_of_ne bad),sel_zero (eqb_of_ne bad)] using [subst_represents,subst_numeratorOf]
    exact zero_padding _

#print axioms row_represents_cleared
#print axioms padded_represents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
