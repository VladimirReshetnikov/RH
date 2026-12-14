import IPRADerivations.Algebra.FiniteSeries.FourierPoints
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPrimitiveLabels

/-! Indexing sites by the increasing list of units modulo the conductor.
The rank counts units strictly below a representative. This gives inverse
lookups even for the unique site of conductor one. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (distinctResidue distinctResidues subst_distinctResidue)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open CoprimeModulus (cop_symm)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (list_length list_lookup listed)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalVacuumCyclotomicPrimitiveLabels (labels label subst_labels count_exact below)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteRank (H x : PTm n) := rank totBody x H
ipra_subst siteRank [rank]

private theorem site_count (H : PTm n) : Γ ⊢[PRAAx] siteRank H H ≐ phi H :=
  (list_length totBody H H).eqSymm.eqTrans (count_exact H)

theorem site_rank (H x : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hx : Γ ⊢[PRAAx] lt x H)
    (cop : Γ ⊢[PRAAx] gcd H x ≐ one) :
    Γ ⊢[PRAAx] lt (siteRank H x) (phi H) ⋏ label H (siteRank H x) ≐ x := by
  have ok : Γ ⊢[PRAAx] neg (inst2 totBody x H ≐ zero) := by
    rw [inst2_tot]
    have bit := eqb_of_eq (cop_symm (Common.pos_of_one_le hH) cop)
    exact .impI (one_ne_zero _ (bit.wk.eqSymm.eqTrans Prf.hyp0))
  have e := listed totBody H H x hx ok
  exact .andI (lt_congr (.eqRefl _) (site_count H) e.andE₁) e.andE₂

theorem rank_label (H i : PTm n) (_hH : Γ ⊢[PRAAx] le one H) (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] siteRank H (label H i) ≐ i := by
  have bound := lt_congr (.eqRefl _) (site_count H).eqSymm hi
  have read := list_lookup totBody H H i bound
  exact (congrAp2 (sumF (sgB totBody)) read (.eqRefl H)).eqTrans (sel_spec totBody bound).andE₂.andE₂

private theorem residue_label (H i : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] rem (entry (labels H) i) H ≐ label H i :=
  (Division.div_mod_of_lt (Common.pos_of_one_le hH) (below H i hi)).andE₂

theorem distinct_labels (H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] distinctResidues H (phi H) (labels H) := by
  unfold distinctResidues
  ipra_enter [hi] with [hH] using [subst_distinctResidue,subst_labels,phi]
  unfold distinctResidue
  ipra_enter [hj,ne,same] with [hH,hi] using [subst_labels,subst_entry,phi,neg,rem]
  have e := (residue_label _ _ hH hi).eqSymm.eqTrans (same.eqTrans (residue_label _ _ hH hj))
  exact ne.impE ((rank_label _ _ hH hi).eqSymm.eqTrans
    ((congrAp2 (sumF (sgB totBody)) e (.eqRefl _)).eqTrans (rank_label _ _ hH hj)))

#print axioms subst_siteRank
#print axioms site_rank
#print axioms rank_label
#print axioms distinct_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
