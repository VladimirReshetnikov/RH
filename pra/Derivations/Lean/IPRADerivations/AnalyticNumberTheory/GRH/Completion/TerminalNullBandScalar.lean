import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandFold

/-! A single vanishing local pivot kills the simultaneous scalar.
If every local pivot is a unit entry equal to one, their product
equals one even for an empty list. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem band_scalar_body_at (p J c P T s : PTm n) :
    Γ ⊢[PRAAx] inst2 bandScalarBody s (pairT T (addressData p J c P)) ≐
      entry (entry T s) (bandAddress p J c P s) := by
  ipra_eval [bandScalarBody,subst_entry,addressData,subst_bandAddress]

theorem band_scalar_zero (p J c P T Q s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q)
    (hz : Γ ⊢[PRAAx] entry (entry T s) (bandAddress p J c P s) ≐ zero) :
    Γ ⊢[PRAAx] bandScalar p J c P T Q ≐ zero :=
  prod_zero_of bandScalarBody hs ((band_scalar_body_at p J c P T s).eqTrans hz)

def bandOnes (p J c P T Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ entry (entry (Syn.shift T) (var 0))
    (bandAddress (Syn.shift p) (Syn.shift J) (Syn.shift c) (Syn.shift P) (var 0)) ≐ one)
ipra_subst bandOnes [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_bandAddress]

theorem band_scalar_one (p J c P T Q : PTm n) (hall : Γ ⊢[PRAAx] bandOnes p J c P T Q) :
    Γ ⊢[PRAAx] bandScalar p J c P T Q ≐ one := by
  apply SumTactics.prod_one_of_bounded bandScalarBody
  ipra_enter [hs] using [subst_addressData]
  exact (band_scalar_body_at _ _ _ _ _ _).eqTrans (hall.allOpen.wk.impE hs)

#print axioms band_scalar_body_at
#print axioms band_scalar_zero
#print axioms band_scalar_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
