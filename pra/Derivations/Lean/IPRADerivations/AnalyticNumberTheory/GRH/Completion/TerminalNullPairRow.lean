import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedLiftedEstimate
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! Pair a rational coefficient row with a second rational body.
The factor on the left can be the normalized signed integer lift of
a determinant product coordinate. -/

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

def pairBody (f : PTm 2) : PTm 2 :=
  multiply (inst2 f (var 0) (sndT (var 1))) (entry (fstT (var 1)) (var 0))

def pairRow (f : PTm 2) (N R y : PTm n) := sum (pairBody f) N (pairT R y)
ipra_subst pairRow [subst_sum]

def integerLiftBody (g : ZB) : PTm 2 := normalize ⟨g.pos,g.neg⟩ one

theorem pair_body_at (f : PTm 2) (R y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairBody f) i (pairT R y) ≐ multiply (inst2 f i y) (entry R i) := by
  unfold inst2
  simp only [pairBody,subst_multiply,subst_inst2,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair,fst_pair] using [subst_multiply,subst_inst2,subst_entry]

theorem integer_lift_body_at (g : ZB) (i y : PTm n) :
    inst2 (integerLiftBody g) i y = normalize (g.val i y) one := by
  simp only [integerLiftBody,inst2,ZB.val,subst_normalize,ZT.subst,one,PTm.subst_succ,PTm.subst_zero]

theorem integer_lift_represents (g : ZB) (i y : PTm n) :
    Γ ⊢[PRAAx] represents (inst2 (integerLiftBody g) i y) (g.val i y) one := by
  rw [integer_lift_body_at]
  exact normalize_preserves_value _ _ (le_refl one)

#print axioms pair_body_at
#print axioms integer_lift_body_at
#print axioms integer_lift_represents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
