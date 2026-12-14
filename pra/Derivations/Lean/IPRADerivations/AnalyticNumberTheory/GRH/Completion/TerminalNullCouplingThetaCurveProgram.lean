import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSplitCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs

/-! # Compute both sides of a single factor comparison

The input program supplies the high precision linear forms. The
univariate curve and the quadratic coefficient are shared. The second
program computes the prefactor from the first and the correction. -/

set_option autoImplicit false
set_option maxHeartbeats 2190000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveAtForm (p k F R S X d L a h B : PTm n) :=
  splitCurve p k F R S d L a h (jetAct (pw p k) F R S (wordLength d L) X B)
ipra_subst curveAtForm [subst_splitCurve,subst_jetAct,subst_wordLength,pw]

def curveProgram (l : PTm 2) (p k F R S X d L a h z : PTm 1) : PTm 2 :=
  curveAtForm (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift X) (Syn.shift d) (Syn.shift L) (Syn.shift a) (Syn.shift h)
    (inst2 l (var 0) (Syn.shift z))

def prefactorProgram (l f : PTm 2) (p k F R S X d L a h z u : PTm 1) : PTm 2 :=
  let Y := curveProgram l p k F R S X d L a h z
  let A := inst2 f (var 0) (Syn.shift u)
  let corrected := removeExponential (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R)
    (Syn.shift S) (Syn.shift X) (Syn.shift d) (Syn.shift L) Y A
  quotientWords (Syn.shift p) (Syn.shift F) (Syn.shift d) (Syn.shift L) corrected

theorem curve_program_at (l : PTm 2) (p k F R S X d L a h z i : PTm 1) :
    inst2 (curveProgram l p k F R S X d L a h z) i (var 0) =
      curveAtForm p k F R S X d L a h (inst2 l i z) := by
  change Syn.subst ![i,var 0] (curveProgram l p k F R S X d L a h z) = _
  simp only [curveProgram,subst_curveAtForm,subst_inst2,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]

theorem prefactor_program_at (l f : PTm 2) (p k F R S X d L a h z u i : PTm 1) :
    let Y := curveAtForm p k F R S X d L a h (inst2 l i z)
    inst2 (prefactorProgram l f p k F R S X d L a h z u) i (var 0) =
      quotientWords p F d L (removeExponential p k F R S X d L Y (inst2 f i u)) := by
  change Syn.subst ![i,var 0] (prefactorProgram l f p k F R S X d L a h z u) = _
  simp only [prefactorProgram,curveProgram,subst_quotientWords,subst_removeExponential,subst_curveAtForm,
    subst_inst2,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]

theorem curve_at_form_factor (p k F R S X d L a h B A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L))
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L
      (removeExponential p k F R S X d L (curveAtForm p k F R S X d L a h B) A)) :
    let Y := curveAtForm p k F R S X d L a h B
    let W := quotientWords p F d L (removeExponential p k F R S X d L Y A)
    Γ ⊢[PRAAx] Y ≐ clearedProduct p k F R S X d L W A (quo d two) := by
  have mask := jet_support_act _ _ _ _ R S _ X _ form
  have van := jet_vanish_act _ _ R S _ X _ _ ord
  exact factor_of_divisibility _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp low
    (split_curve_support _ _ _ _ _ _ _ _ _ _ mask)
    (split_curve_unit _ _ _ _ _ _ _ _ _ _ hp hq hF hR mask van) div

#print axioms curve_program_at
#print axioms prefactor_program_at
#print axioms curve_at_form_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
