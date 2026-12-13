import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairProduct

/-! Use the product of the original denominators even at the padded
words. The zero contributions require no change in the multiplier. -/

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

private theorem subst_cleared {m : ℕ} (σ : Fin n → PTm m) (Q D X R : PTm n) :
    Syn.subst σ (clearedWords Q D X R) =
      clearedWords (Syn.subst σ Q) (Syn.subst σ D) (Syn.subst σ X) (Syn.subst σ R) := by
  simp only [clearedWords,subst_padded,clearRow,Foundations.MasterCertificate.subst_sequence,
    subst_pairT,subst_rowDenominator,pw,subst_ap2]

theorem padded_pair_represents (Q D X R : PTm n) (f : ZB) (y : PTm n) :
    let m := pw D Q
    Γ ⊢[PRAAx] represents (pairRow (integerLiftBody f) m (padded Q D X R) y)
      (liftedCoordinate f m (clearedWords Q D X R) y) (rowDenominator R m) := by
  intro m
  apply pair_row_represents _ _ _ _ _ _ (Common.one_le_of_pos (rowDenominator_positive R m))
  dsimp only [m]
  ipra_enter [hi] using [subst_represents,subst_entry,subst_numeratorOf,subst_padded,
    subst_cleared,subst_rowDenominator,pw]
  exact padded_represents _ _ _ _ _ hi

#print axioms padded_pair_represents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
