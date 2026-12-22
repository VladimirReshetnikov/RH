import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairPadding

/-! The exact integer dot product represents the sum of normalized
rational products over a common denominator. The input row retains
its original, independently chosen rational codes. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pair_term_represents (f : ZB) (R T W y i : PTm n)
    (h : Γ ⊢[PRAAx] represents (entry R i) (numeratorOf (entry T i)) W) :
    Γ ⊢[PRAAx] represents (inst2 (pairBody (integerLiftBody f)) i (pairT R y))
      ((liftedRow f).val i (pairT T y)) W := by
  ipra_rw [pair_body_at] using [subst_represents]
  have term := represents_multiply _ _ _ _ _ _ (integer_lift_represents f i y) h
  have e := lifted_row_at (Γ := Γ) f T y i
  ipra_lc [represents, ZB.val] ZT.toZ_eq term +
    𝔞 (denominatorOf (multiply (inst2 (integerLiftBody f) i y) (entry R i))) * ZT.toZ_eq e

theorem pair_row_represents (f : ZB) (N R T W y : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      represents (entry (Syn.shift R) (var 0)) (numeratorOf (entry (Syn.shift T) (var 0))) (Syn.shift W))) :
    Γ ⊢[PRAAx] represents (pairRow (integerLiftBody f) N R y) (liftedCoordinate f N T y) W := by
  apply sum_represents (pairBody (integerLiftBody f)) (liftedRow f) N (pairT R y) (pairT T y) W hw
  ipra_enter [hi] using [subst_pairT]
  exact pair_term_represents f _ _ _ _ _ (rows.allOpen.wk.impE hi)

#print axioms pair_term_represents
#print axioms pair_row_represents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
