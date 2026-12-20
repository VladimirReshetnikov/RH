import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Core.CongruenceTactic

/-! # The mean of a Gaussian rational polynomial over a finite sample -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeCircularMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (evaluate subst_evaluate qmul ofGaussian)
open GaussianRationalFiniteSum (sum)
open ComplexLogarithmRemainder (oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluationBody : PTm 2 := evaluate (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def circularMean (C S m : PTm n) :=
  qmul (ofGaussian oneCode m) (sum evaluationBody m (pairT C S))

theorem evaluation_at (C S i : PTm n) :
    Γ ⊢[PRAAx] inst2 evaluationBody i (pairT C S) ≐ evaluate C (entry S i) := by
  simp only [evaluationBody, inst2, subst_evaluate, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (evaluate (var 0) (entry (var 1) (var 2)) : PTm 3)
    with [fst_pair _ _, snd_pair _ _, .eqRefl i] using [subst_evaluate, subst_entry]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeCircularMean
