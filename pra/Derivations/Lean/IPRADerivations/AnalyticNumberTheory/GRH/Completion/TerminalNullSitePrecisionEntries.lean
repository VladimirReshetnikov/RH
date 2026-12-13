import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSupport

/-! Compare all coefficients at a common modulus with a quantifier-free equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def same (q F A B : PTm n) :=
  coordinateExpansion q F A ≐ coordinateExpansion q F B
ipra_subst same [subst_coordinateExpansion]

theorem same_at (q F A B i : PTm n)
    (h : Γ ⊢[PRAAx] same q F A B) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] rem (entry A i) q ≐ rem (entry B i) q :=
  (coordinate_expansion_at q F A i hi).eqSymm.eqTrans
    ((entry_congr h (.eqRefl i)).eqTrans (coordinate_expansion_at q F B i hi))

theorem same_of_entries (q F A B : PTm n)
    (h : Γ ⊢[PRAAx] equalResidues q F A B) :
    Γ ⊢[PRAAx] same q F A B := by
  unfold same
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] using [subst_coordinateExpansion]
  exact (coordinate_expansion_at _ _ _ _ hi).eqTrans
    ((h.allOpen.wk.impE hi).eqTrans (coordinate_expansion_at _ _ _ _ hi).eqSymm)

theorem drop_rem {p k H a : PTm n} (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] le k H) :
    Γ ⊢[PRAAx] rem (rem a (pw p H)) (pw p k) ≐ rem a (pw p k) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have factor := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add p k (monus H k))
  exact Division.rem_rem_of_mul (Common.pos_pw pos k) (Common.pos_pw pos H) factor

#print axioms same_at
#print axioms same_of_entries
#print axioms drop_rem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
