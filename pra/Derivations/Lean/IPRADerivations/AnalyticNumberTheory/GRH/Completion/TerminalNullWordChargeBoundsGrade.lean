import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeBounds

/-! The edge estimate applies separately to every occurrence. A label
outside the required degree needs no additional validity assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open ReplayLinear (gradesAt)

theorem factor_equations (a : FamilyNetwork n) (H b D I d J T m i v : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw a.p (entry J i)))
    (valid : Γ ⊢[PRAAx] factorValid a.Q a.r b a.degree (occurrence T i v))
    (room : Γ ⊢[PRAAx] lt (pw a.p (entry a.edges (atomE (occurrence T i v)))) d) :
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I
      (occurrence (factorGrades a.p J T m d (slotCount a.Q b) (gradesAt a b I)) i v)
      (occurrence (factorValues a H b d J T m) i v) := by
  ipra_rw [factor_grade_at _ _ _ _ _ _ _ _ _ hi hv, factor_value_at a H b d J T m i v hi hv]
    using [subst_gradedEquations]
  exact edge_coefficient_grade a H b D I _ _ _ d _ _ hp hI hb perm lim
    valid.andE₁ valid.andE₂.andE₁ valid.andE₂.andE₂.andE₁ room valid.andE₂.andE₂.andE₂

#print axioms factor_equations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
