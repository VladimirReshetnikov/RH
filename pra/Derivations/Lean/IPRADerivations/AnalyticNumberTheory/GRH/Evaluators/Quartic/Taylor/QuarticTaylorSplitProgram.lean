import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCore
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorScheduledTable
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDegree
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicNormalization
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicApplications

/-!
# Tagged rational splitting of the scheduled quartic Taylor table

The exact degree scan skips leading zero coefficients. On success the
existing monic splitter receives the trimmed and normalized table. Its
roots are in the centered variable. A failed scan returns a zero leading
coefficient, an empty root list and the canonical zero polynomial.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length empty)
open GaussianRationalHorner (evaluate qzero qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open GaussianRationalCoefficientScaling (scaled)
open RationalArgmin (rationalLE)
open GaussianRationalReciprocal (normNumerator)
open QuarticTaylorScheduledTable (scheduledTable scheduled_length)
open QuarticTaylorBudgets (termCount termCount_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (m J k : PTm n) : PTm n := scheduledTable m J k
def horizon (m J k : PTm n) : PTm n := pred (termCount m J k)

def status (m J k : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.flag (source m J k) (horizon m J k)
def degree (m J k : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.degree (source m J k) (horizon m J k)
def trim (m J k : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.trimmed (source m J k) (horizon m J k)
def lead (m J k : PTm n) : PTm n := entry (trim m J k) zero
def monic (m J k : PTm n) : PTm n := GaussianRationalMonicNormalization.normalized (trim m J k)

def monicSplit (m J k t : PTm n) : PTm n :=
  GaussianMonicApplications.run (monic m J k) (degree m J k) one (pw two t)

/-- The tag is the exact least-nonzero-coefficient scan. The success
payload contains the original leading coefficient and the centered split. -/
def output (m J k t : PTm n) : PTm n :=
  GaussianTaylorSplitCore.output (source m J k) (horizon m J k) t

def outputF : PR 4 :=
  PTm.toPR (output (var 0) (var 1) (var 2) (var 3) : PTm 4)

def run (m J k t : PTm n) : PTm n := ConciseIPRA.PTm.app outputF ![m,J,k,t]
def returnedStatus (m J k t : PTm n) : PTm n := fstT (run m J k t)
def returnedLead (m J k t : PTm n) : PTm n := fstT (sndT (run m J k t))
def returnedRoots (m J k t : PTm n) : PTm n := fstT (sndT (sndT (run m J k t)))
def returnedMonic (m J k t : PTm n) : PTm n := sndT (sndT (sndT (run m J k t)))

/-- The reconstructed polynomial with the selected original leading coefficient. -/
def returnedPolynomial (m J k t : PTm n) : PTm n :=
  scaled (returnedMonic m J k t) (returnedLead m J k t)

ipra_subst source [QuarticTaylorScheduledTable.subst_scheduledTable]
ipra_subst horizon [QuarticTaylorBudgets.subst_termCount,PTm.subst_pred]
ipra_subst status [GaussianRationalPolynomialDegree.subst_flag]
ipra_subst degree [GaussianRationalPolynomialDegree.subst_degree]
ipra_subst trim [GaussianRationalPolynomialDegree.subst_trimmed]
ipra_subst lead [LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]
ipra_subst monic [GaussianRationalMonicNormalization.subst_normalized]
ipra_subst monicSplit [GaussianMonicApplications.subst_run]
ipra_subst output [GaussianTaylorSplitCore.subst_output]
ipra_subst run
ipra_subst returnedStatus
ipra_subst returnedLead
ipra_subst returnedRoots
ipra_subst returnedMonic
ipra_subst returnedPolynomial

theorem program_at (m J k t : PTm n) : Γ ⊢[PRAAx] run m J k t ≐ output m J k t := by
  simpa [run,outputF] using
    toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) (var 3) : PTm 4) ![m,J,k,t]

theorem source_length (m J k : PTm n) :
    Γ ⊢[PRAAx] length (source m J k) ≐ succ (horizon m J k) :=
  (scheduled_length m J k).eqTrans (Common.pos_of_one_le (termCount_positive m J k))

theorem run_eq_core (m J k t : PTm n) : Γ ⊢[PRAAx]
    run m J k t ≐ GaussianTaylorSplitCore.run (source m J k) (horizon m J k) t :=
  (program_at m J k t).eqTrans (GaussianTaylorSplitCore.program_at _ _ _).eqSymm

private theorem returned_lead_eq (m J k t : PTm n) : Γ ⊢[PRAAx]
    returnedLead m J k t ≐ GaussianTaylorSplitCore.returnedLead (source m J k) (horizon m J k) t :=
  congrFst (congrSnd (run_eq_core m J k t))

private theorem returned_roots_eq (m J k t : PTm n) : Γ ⊢[PRAAx]
    returnedRoots m J k t ≐ GaussianTaylorSplitCore.returnedRoots (source m J k) (horizon m J k) t :=
  congrFst (congrSnd (congrSnd (run_eq_core m J k t)))

private theorem returned_monic_eq (m J k t : PTm n) : Γ ⊢[PRAAx]
    returnedMonic m J k t ≐ GaussianTaylorSplitCore.returnedMonic (source m J k) (horizon m J k) t :=
  congrSnd (congrSnd (congrSnd (run_eq_core m J k t)))

theorem returned_polynomial_eq_core (m J k t : PTm n) : Γ ⊢[PRAAx]
    returnedPolynomial m J k t ≐
      GaussianTaylorSplitCore.returnedPolynomial (source m J k) (horizon m J k) t := by
  unfold returnedPolynomial GaussianTaylorSplitCore.returnedPolynomial
  ipra_congr (scaled (var 0) (var 1) : PTm 2) with [returned_monic_eq m J k t,returned_lead_eq m J k t]

theorem returned_status (m J k t : PTm n) : Γ ⊢[PRAAx]
    returnedStatus m J k t ≐ status m J k :=
  (congrFst (program_at _ _ _ _)).eqTrans (fst_pair _ _)

theorem status_cases (m J k : PTm n) : Γ ⊢[PRAAx] (status m J k ≐ zero) ⋎ (status m J k ≐ one) :=
  GaussianRationalPolynomialDegree.flag_cases _ _

theorem success_iff_nonzero (m J k : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (status m J k ≐ one)
      (GaussianRationalPolynomialDegree.nonzeroCoefficients (source m J k) (horizon m J k)) :=
  GaussianRationalPolynomialDegree.success_iff_nonzero _ _

theorem failure_iff_all_zero (m J k : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (status m J k ≐ zero)
      (GaussianRationalPolynomialDegree.allZero (source m J k) (horizon m J k)) :=
  GaussianRationalPolynomialDegree.failure_iff_all_zero _ _

theorem failure_evaluation (m J k z : PTm n)
    (h : Γ ⊢[PRAAx] status m J k ≐ zero) :
    Γ ⊢[PRAAx] evaluate (source m J k) z ≐ qzero :=
  GaussianTaylorSplitCore.failure_evaluation _ _ z (source_length m J k) h

theorem success_lead (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] returnedLead m J k t ≐ lead m J k :=
  (returned_lead_eq m J k t).eqTrans (GaussianTaylorSplitCore.success_lead _ _ t h)

/-- The leading value returned by the literal program is the recoded
entry at the original scan index. -/
theorem selected_lead (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] returnedLead m J k t ≐ GaussianTranslatedNonconstant.recode
      (entry (source m J k) (GaussianRationalPolynomialDegree.first (source m J k) (horizon m J k))) :=
  (returned_lead_eq m J k t).eqTrans (GaussianTaylorSplitCore.selected_lead _ _ t h)

theorem failure_output (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ zero) :
    Γ ⊢[PRAAx] returnedLead m J k t ≐ qzero ⋏
      (returnedRoots m J k t ≐ empty ⋏
        returnedMonic m J k t ≐ GaussianRationalPolynomialDegree.zeroPolynomial) := by
  have hf := GaussianTaylorSplitCore.failure_output (source m J k) (horizon m J k) t h
  exact .andI ((returned_lead_eq m J k t).eqTrans hf.andE₁)
    (.andI ((returned_roots_eq m J k t).eqTrans hf.andE₂.andE₁)
      ((returned_monic_eq m J k t).eqTrans hf.andE₂.andE₂))

/-- The returned leading coefficient is the canonical first nonzero
coefficient selected from the original scheduled table. -/
theorem lead_positive (m J k : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] le one (normNumerator (lead m J k)) :=
  GaussianTaylorSplitCore.lead_positive (source m J k) (horizon m J k) h

theorem monic_length (m J k : PTm n) : Γ ⊢[PRAAx] length (monic m J k) ≐ succ (degree m J k) :=
  GaussianTaylorSplitCore.monic_length (source m J k) (horizon m J k)

theorem monic_head (m J k : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] entry (monic m J k) zero ≐ qone :=
  GaussianTaylorSplitCore.monic_head (source m J k) (horizon m J k) h

theorem exact_unscale (m J k z : PTm n)
    (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] qmul (lead m J k) (evaluate (monic m J k) z) ≐ evaluate (source m J k) z :=
  GaussianTaylorSplitCore.exact_unscale (source m J k) (horizon m J k) z (source_length m J k) h

theorem root_count (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] length (returnedRoots m J k t) ≐ degree m J k :=
  (congrFst (returned_roots_eq m J k t)).eqTrans (GaussianTaylorSplitCore.root_count _ _ t h)

theorem root_count_bound (m J k t : PTm n) :
    Γ ⊢[PRAAx] le (length (returnedRoots m J k t)) (horizon m J k) :=
  le_congr (congrFst (returned_roots_eq m J k t)).eqSymm (.eqRefl _)
    (GaussianTaylorSplitCore.root_count_bound _ _ t)

theorem returned_monic_length (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] length (returnedMonic m J k t) ≐ succ (degree m J k) :=
  (congrFst (returned_monic_eq m J k t)).eqTrans (GaussianTaylorSplitCore.returned_monic_length _ _ t h)

theorem returned_product_evaluation (m J k t z : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] evaluate (returnedPolynomial m J k t) z ≐
      qmul (returnedLead m J k t)
        (GaussianRationalReconstruction.product (returnedRoots m J k t) (degree m J k) z) := by
  refine (GaussianRationalFiniteRoots.evaluate_congr (returned_polynomial_eq_core m J k t) (.eqRefl z)).eqTrans
    ((GaussianTaylorSplitCore.returned_product_evaluation _ _ t z h).eqTrans
      (qmul_congr (returned_lead_eq m J k t).eqSymm ?_))
  dsimp only [GaussianTaylorSplitCore.degree,degree]
  ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
    with [(returned_roots_eq m J k t).eqSymm,.eqRefl _,.eqRefl _]

/-- The actual returned split satisfies the coefficient tolerance of the
monic factorization at every positive computed degree. -/
theorem coefficient_error (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one)
    (hd : Γ ⊢[PRAAx] le one (degree m J k)) :
    Γ ⊢[PRAAx] rationalLE
      (coefficientNorm (subCoefficients (monic m J k) (returnedMonic m J k t) (succ (degree m J k))))
      (GaussianFactorBudget.eta one (pw two t)) := by
  refine RationalArgmin.rationalLE_congr ?_ (.eqRefl _) (GaussianTaylorSplitCore.coefficient_error _ _ t h hd)
  dsimp only [GaussianTaylorSplitCore.monic,monic,GaussianTaylorSplitCore.trim,trim,
    GaussianTaylorSplitCore.degree,degree]
  ipra_congr (coefficientNorm (subCoefficients (var 0) (var 1) (var 2)) : PTm 3)
    with [.eqRefl _,(returned_monic_eq m J k t).eqSymm,.eqRefl _]

/-- Successful constant input is reproduced exactly by the empty product. -/
theorem constant_evaluation (m J k t z : PTm n)
    (h : Γ ⊢[PRAAx] status m J k ≐ one)
    (hd : Γ ⊢[PRAAx] degree m J k ≐ zero) :
    Γ ⊢[PRAAx] evaluate (returnedPolynomial m J k t) z ≐ evaluate (source m J k) z :=
  (GaussianRationalFiniteRoots.evaluate_congr (returned_polynomial_eq_core m J k t) (.eqRefl z)).eqTrans
    (GaussianTaylorSplitCore.constant_evaluation _ _ t z (source_length m J k) h hd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitProgram
