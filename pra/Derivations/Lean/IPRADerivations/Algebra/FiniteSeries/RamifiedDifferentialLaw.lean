import IPRADerivations.Algebra.FiniteSeries.RamifiedLogSums

/-! # The ramified differential coefficient equation

The inverse table ω may have been altered at degree I. Only
coefficients with sI strictly below d contribute after multiplication
by a jet vanishing at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedDifferentialLaw (q F R S d I ρ W ω : PTm n) :=
  let i := var 0 * Syn.shift I
  let mul := coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
  let pow := coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift ρ)
  Fm.all (lt i (Syn.shift d) ⟶
    mul (pow (var 0 + eqb (var 0) one)) (entry (Syn.shift ω) i) ≐
      mul (pow (var 0)) (entry (Syn.shift W) i))
omit [Coefficients] in
ipra_subst ramifiedDifferentialLaw [Syn.subst_shift,Syn.shift_subst,subst_eqb,subst_entry,
  subst_coeffMul,subst_coeffPower]

theorem ramified_differential_exact (p h F R S d I ρ W ω s : PTm n)
    (law : Γ ⊢[PRAAx] ramifiedDifferentialLaw (pw p h) F R S d I ρ W ω)
    (live : Γ ⊢[PRAAx] lt (s*I) d) :
    let q := pw p h
    Γ ⊢[PRAAx] ramifiedDifferential p h F R S ρ s (entry ω (s*I)) ≐
      coeffMul q F R S (coeffPower q F R S ρ s) (entry W (s*I)) := by
  ipra_specialize law at s as row with [live] using [ramifiedDifferentialLaw,subst_coeffMul,
    subst_coeffPower,subst_eqb,subst_entry]
  exact row

#print axioms ramified_differential_exact

end LeanProofs.IPRA.Algebra.FiniteSeries
