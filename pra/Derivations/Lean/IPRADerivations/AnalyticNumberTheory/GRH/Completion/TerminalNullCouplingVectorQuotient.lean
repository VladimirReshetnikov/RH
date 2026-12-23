import IPRADerivations.Algebra.FiniteAlgebra.ExactDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrimitive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! An imprimitive power is a scalar multiple of its pointwise quotient.
The unit law ensures the original power already has reduced coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (exact_vector_quotient)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Primes (prime)
open LeanProofs.IPRA.Algebra.FiniteSeries (one_fixes_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientBody quotientVector subst_quotientVector quotient_vector_at)

theorem imprimitive_at (p F T l : PTm n) (h : Γ ⊢[PRAAx] neg (primitiveVector p F T))
    (hl : Γ ⊢[PRAAx] lt l F) : Γ ⊢[PRAAx] dvd p (entry T l) := by
  have get {Δ : List (Fm PTm n)} (hall : Δ ⊢[PRAAx] Fm.all
      (lt (var 0) (Syn.shift F) ⟶ dvd (Syn.shift p) (entry (Syn.shift T) (var 0)))) :
      Δ ⊢[PRAAx] lt l F ⟶ dvd p (entry T l) := by
    simpa only [Fm.subst_imp,subst_lt,FactorVector.subst_dvd,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using hall.allE l
  ipra_by_contra miss with *
  exact h.impE (.impI (miss.wk.impE ((get Prf.hyp0).impE hl.wk)))

theorem monic_power_reduced (q F R S X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] scalarVector q F one (monicPower q F R S X i) ≐ monicPower q F R S X i := by
  let _ := rawPresentation.coefficients
  exact one_fixes_power q F R S X i hq hF hR

theorem power_of_imprimitive (q F R S p X i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (h : Γ ⊢[PRAAx] neg (primitiveVector p F (monicPower q F R S X i))) :
    Γ ⊢[PRAAx] monicPower q F R S X i ≐
      scalarVector q F p (quotientVector p F (monicPower q F R S X i)) := by
  refine (exact_vector_quotient q F p _ (le_trans Common.one_le_two hp.andE₁)
    (monic_power_reduced q F R S X i hq hF hR) ?_).eqSymm
  ipra_enter [hl] with [h] using [neg,subst_primitiveVector,subst_monicPower]
  exact imprimitive_at _ _ _ _ h hl

#print axioms imprimitive_at
#print axioms monic_power_reduced
#print axioms power_of_imprimitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
