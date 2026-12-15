import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidues

/-! Indexing the increasing list of units modulo H.
The rank counts units strictly below a representative. This gives inverse
lookups even for the unique residue modulo one. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open CoprimeModulus (cop_symm)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (list_length list_lookup listed)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitRank (H x : PTm n) := rank totBody x H
ipra_subst unitRank [rank]

private theorem site_count (H : PTm n) : Γ ⊢[PRAAx] unitRank H H ≐ phi H :=
  (list_length totBody H H).eqSymm.eqTrans (count_exact H)

theorem unit_rank (H x : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hx : Γ ⊢[PRAAx] lt x H)
    (cop : Γ ⊢[PRAAx] gcd H x ≐ one) :
    Γ ⊢[PRAAx] lt (unitRank H x) (phi H) ⋏ label H (unitRank H x) ≐ x := by
  have ok : Γ ⊢[PRAAx] neg (inst2 totBody x H ≐ zero) := by
    rw [inst2_tot]
    have bit := eqb_of_eq (cop_symm (Common.pos_of_one_le hH) cop)
    exact .impI (one_ne_zero _ (bit.wk.eqSymm.eqTrans Prf.hyp0))
  have e := listed totBody H H x hx ok
  exact .andI (lt_congr (.eqRefl _) (site_count H) e.andE₁) e.andE₂

theorem rank_label (H i : PTm n) (_hH : Γ ⊢[PRAAx] le one H) (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] unitRank H (label H i) ≐ i := by
  have bound := lt_congr (.eqRefl _) (site_count H).eqSymm hi
  have read := list_lookup totBody H H i bound
  exact (congrAp2 (sumF (sgB totBody)) read (.eqRefl H)).eqTrans (sel_spec totBody bound).andE₂.andE₂

#print axioms subst_unitRank
#print axioms unit_rank
#print axioms rank_label

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
