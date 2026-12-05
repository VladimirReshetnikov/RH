import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorScheduledTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCoreReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitSuccessReading

/-!
# The literal rational split of the principal coefficient table

The original tagged scan, monic factor descent, dyadic tolerance and
translation by the report anchor act on the actual principal buffer.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorCoefficientReading (eval_anchor)
open QuarticTaylorBudgets (termCountFor_positive)
open QuadraticTaylorSplit (horizon splitStage)
open PrincipalTaylorScheduledTable (scheduledTable scheduled_length read_scheduled_at_two_margin)
open QuarticTaylorScheduledTable (twoQuery)
open QuarticTaylorDiskProgram (translated translated_length)
open OneSidedSplitPolynomial (splitPolynomial)
open GaussianRationalHorner (evaluate)
open StandardGaussian (readGaussian)
open GaussianTaylorSplitCoreReading (translated_buffer_eval)
open scoped BigOperators Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q J k : PTm n) : PTm n := scheduledTable q J k

def status (q J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedStatus (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def roots (q J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedRoots (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def leading (q J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedLead (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def reportRoots (q J k : PTm n) : PTm n := translated (roots q J k) (anchor J)

def output (q J k : PTm n) : PTm n :=
  pairT (status q J k) (pairT (leading q J k) (reportRoots q J k))

/-- Tag, original lead, and translated rational roots of the actual buffer. -/
def outputF : PR 3 :=
  PTm.toPR (output (var 0) (var 1) (var 2) : PTm 3)

ipra_subst source [PrincipalTaylorScheduledTable.subst_scheduledTable]
ipra_subst status [GaussianTaylorSplitCore.subst_returnedStatus, QuadraticTaylorSplit.subst_horizon,
  QuadraticTaylorSplit.subst_splitStage]
ipra_subst roots [GaussianTaylorSplitCore.subst_returnedRoots, QuadraticTaylorSplit.subst_horizon,
  QuadraticTaylorSplit.subst_splitStage]
ipra_subst leading [GaussianTaylorSplitCore.subst_returnedLead, QuadraticTaylorSplit.subst_horizon,
  QuadraticTaylorSplit.subst_splitStage]
ipra_subst reportRoots [QuarticTaylorDiskProgram.subst_translated,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst output

theorem output_at (q J k : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app outputF ![q,J,k] ≐ output q J k := by
  simpa [outputF] using
    toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) : PTm 3) ![q,J,k]

theorem source_length (q J k : PTm n) : Γ ⊢[PRAAx]
    length (source q J k) ≐ succ (horizon q J k) :=
  (scheduled_length q J k).eqTrans (Common.pos_of_one_le (termCountFor_positive q J k))

theorem report_root_count_bound (q J k : PTm n) : Γ ⊢[PRAAx]
    le (length (reportRoots q J k)) (horizon q J (succ k)) :=
  le_congr (translated_length (roots q J k) (anchor J)).eqSymm (.eqRefl _)
    (GaussianTaylorSplitCore.root_count_bound (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k))

/-- The explicit scheduled degree also bounds the number of returned occurrences. -/
theorem read_report_root_count_bound (q J k : PTm n) (e : Fin n → ℕ) :
    termValue (length (reportRoots q J k)) e <
      QuarticTaylorApproximation.terms (termValue q e) (termValue J e) (termValue k e+1) :=
  QuadraticTaylorSplit.read_report_root_count_bound_for _ q J k e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The splitter's standard-model degree flag succeeds on the genuine
principal table at sufficient scheduled precision. -/
theorem read_flag (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 2 ≤ termValue k e) :
    termValue (GaussianTaylorSplitCore.status (source q J (succ k)) (horizon q J (succ k))) e = 1 :=
  QuarticTaylorSplitSuccessReading.read_flag_of_nonzero_horner
    (source q J (succ k)) (horizon q J (succ k)) (twoQuery J) e (source_length q J (succ k))
    (norm_pos_iff.1 ((show (0 : ℝ) < 1/8 by norm_num).trans_le
      (read_scheduled_at_two_margin q J (succ k) e hq
        (show 3 ≤ termValue (succ k) e by rw [StandardArithmetic.eval_succ]; omega))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem read_returned_status (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 2 ≤ termValue k e) :
    termValue (status q J k) e = 1 :=
  (StandardArithmetic.eval_eq e
    (GaussianTaylorSplitCore.returned_status (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k))).trans
    (read_flag q J k e hq hk)

/-- The tagged PR3 output takes the success branch under the same inputs. -/
theorem read_output_status (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 2 ≤ termValue k e) :
    termValue (fstT (ConciseIPRA.PTm.app outputF ![q,J,k])) e = 1 :=
  (StandardArithmetic.eval_eq e ((congrFst (output_at q J k)).eqTrans (fst_pair _ _))).trans
    (read_returned_status q J k e hq hk)

/-- The ordinary polynomial formed from the actual translated output roots. -/
noncomputable def reportPolynomial (q J k : PTm n) (e : Fin n → ℕ) : Polynomial ℂ :=
  splitPolynomial (Finset.range (termValue (length (reportRoots q J k)) e))
    (fun i => readGaussian (entry (reportRoots q J k) (num i)) e)
    (readGaussian (leading q J k) e)

/-- The translated rational product evaluates as the actual splitter's
centered polynomial at the corresponding original query. -/
theorem reportPolynomial_eval (q J k : PTm n) (e : Fin n → ℕ) (z : ℂ)
    (hq : 0 < termValue q e) (hk : 2 ≤ termValue k e) :
    (reportPolynomial q J k e).eval z =
      (StandardGaussianFiniteFolds.bufferPolynomial (GaussianTaylorSplitCore.returnedPolynomial
        (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)) e).eval
          (z-(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)) := by
  simpa only [reportPolynomial,reportRoots,roots,leading,eval_anchor] using
    translated_buffer_eval (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)
      (anchor J) e ((GaussianTaylorSplitCoreReading.holds_one _ e).2 (read_flag q J k e hq hk)) z

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorSplit
