import IPRADerivations.Algebra.FiniteSeries.LogWeightRows

/-! # Exact representatives for the logarithmic differential

The table ω omits one factor of p at s = 1. Compare its scaled
entries to W after normalization, only through degree d−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logDifferentialLaw (p h F d W ω : PTm n) :=
  let q := pw (Syn.shift p) (Syn.shift h)
  let I := pred (pw (Syn.shift p) two)
  Fm.all (lt (var 0 * I) (Syn.shift d) ⟶
    coeffScale q (Syn.shift F) (pw (Syn.shift p) (eqb (var 0) one))
      (entry (Syn.shift ω) (var 0 * I)) ≐
    coeffScale q (Syn.shift F) one (entry (Syn.shift W) (var 0 * I)))
omit [Coefficients] in
ipra_subst logDifferentialLaw [pw,subst_coeffScale,subst_eqb,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem log_differential_exact (p h F R S U s W ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : let q := pw p h
      Γ ⊢[PRAAx] coeffScale q F (pw p (eqb s one)) ω ≐ coeffScale q F one W) :
    let q := pw p h
    Γ ⊢[PRAAx] logDifferential p h F R S U s ω ≐
      coeffScale q F (pw p s) (coeffMul q F R S (coeffPower q F R S U s) W) := by
  let q := pw p h
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  refine (log_differential_row p h F R S U s ω _ hp hF row.eqSymm).eqTrans ?_
  ipra_rw [coeff_scalar_right _ _ _ _ _ _ _ pos hF,one_product _ _ _ _ _ _ pos]
    using [subst_coeffScale]

#print axioms log_differential_exact

end LeanProofs.IPRA.Algebra.FiniteSeries
