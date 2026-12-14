import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSparse

/-! Encode a prefactor as a single sparse term. Evaluation multiplies each coordinate by the encoded power of the sample. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (weighted_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def single (j B : PTm n) := make (var 1) one (pairT j B)
ipra_subst single [subst_make]

theorem count_single (j B : PTm n) : Γ ⊢[PRAAx] count (single j B) ≐ one :=
  count_make _ _ _

theorem single_term (j B : PTm n) : Γ ⊢[PRAAx] term (single j B) zero ≐ pairT j B :=
  term_make (var 1) one (pairT j B) zero (le_refl one)

theorem single_exponent (j B : PTm n) : Γ ⊢[PRAAx] exponent (single j B) zero ≐ j :=
  (single_term j B).fstE

theorem single_vector (j B : PTm n) : Γ ⊢[PRAAx] vector (single j B) zero ≐ B :=
  (single_term j B).sndE

theorem eval_single_coordinate (q F j B z l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (eval q F (single j B) z) l ≐ rem (pw z j * entry B l) q := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  have c : Γ ⊢[PRAAx] count (single j B) ≐ succ zero := count_single _ _
  ipra_rw [c,sum_succ',sum_zero,zero_add,coordinate_at,single_exponent,single_vector]
    using [subst_entry]

#print axioms count_single
#print axioms single_term
#print axioms single_exponent
#print axioms single_vector
#print axioms eval_single_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
