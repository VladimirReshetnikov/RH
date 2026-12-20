import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Foundations.StandardModel.StandardArithmetic

/-! # Reading an entry of a coded sequence in the standard model -/

namespace LeanProofs.IPRA.Foundations.StandardSequence

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic (eval_inst2)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {k : ℕ}

/-- The value at index `i` of the sequence coded by `p`. -/
def entryValue (p i : ℕ) : ℕ := termValue (entry (var 0 : PTm 2) (var 1)) ![p, i]

/-- Lookup depends only on the two input values, in any environment. -/
theorem eval_entry (P i : PTm k) (e : Fin k → ℕ) :
    termValue (entry P i) e = entryValue (termValue P e) (termValue i e) := by
  simpa only [inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, entryValue]
    using eval_inst2 (entry (var 0 : PTm 2) (var 1)) P i e

end LeanProofs.IPRA.Foundations.StandardSequence
