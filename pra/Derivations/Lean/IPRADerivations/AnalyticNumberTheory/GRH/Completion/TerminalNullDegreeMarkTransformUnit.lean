import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransformProduct

/-! The weight of the constant coefficient is one. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 3500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalSyntheticDivision (qone qmul_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (scalarOne embed subst_embed embed_one)
open RationalGaussianRealPart (embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight_zero (d U w : PTm n) : Γ ⊢[PRAAx] weight d U w zero ≐ qone := by
  have idx : Γ ⊢[PRAAx] payload d U zero ≐ zero := rem_zero _
  exact (MonomialValue.monomial_congr idx).eqTrans (MonomialValue.monomial_zero w (succ d) U)

theorem weighted_constant (d U w P A : PTm n)
    (hp : Γ ⊢[PRAAx] embed (entry P zero) ≐ qone) (ha : Γ ⊢[PRAAx] entry A zero ≐ qone) :
    Γ ⊢[PRAAx] weightedEntries P A zero d U w := by
  have ok : Γ ⊢[PRAAx] weightedEntry P d U w zero ≐ entry A zero :=
    (qmul_congr (weight_zero d U w) hp).eqTrans ((qmul_one_right qone qone_canonical).eqTrans ha.eqSymm)
  unfold weightedEntries
  ipra_enter [hi,_hc] with [ok] using [subst_weightedEntry,subst_entry,subst_cutoff]
  ipra_rw [le_antisymm (Common.le_of_lt_succ hi) (zero_le _)] using [subst_entry,subst_weightedEntry]
  exact ok

theorem weighted_one (d U w : PTm n) :
    Γ ⊢[PRAAx] weightedEntries (GaussianRationalMonicReduction.singleton scalarOne) (GaussianRationalMonicReduction.singleton qone) zero d U w :=
  weighted_constant d U w (GaussianRationalMonicReduction.singleton scalarOne) (GaussianRationalMonicReduction.singleton qone)
    ((embed_congr (singleton_lookup scalarOne)).eqTrans embed_one) (singleton_lookup qone)

#print axioms weight_zero
#print axioms weighted_constant
#print axioms weighted_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
