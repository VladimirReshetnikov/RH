import IPRADerivations.Analysis.Polynomials.Products.RationalAddressComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorPackets

/-! # Exact reindexing of the original table

When an address dictionary fixes every lookup, applying it to a packet
template before installing the selected basis leaves all decoded
packets unchanged. This includes the auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (long short)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (subst_table)
open RationalAddressMap (fixesLookup subst_fixesLookup matrix_after)
open RationalArithmetic (select_one select_zero)
open RationalTableExt (list_ext sameList table_ext sameCells)
open TableAddress (addresses)
open TerminalThetaPolynomial (response group support subst_group subst_support
  withSupport subst_withSupport template_parts assemble_selected assemble_auxiliary)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W B c j k r : PTm n}

theorem direct_after (U N G : PTm n) (ok : Γ ⊢[PRAAx] fixesLookup W B) :
    Γ ⊢[PRAAx] direct W (direct B U N G) N G ≐ direct W U N G := by
  unfold direct
  refine Common.congrPairT ?_ ?_
  · ipra_rw [fst_pair _ _] using [subst_matrix]
    exact matrix_after _ _ _ ok
  · ipra_rw [snd_pair _ _] using [subst_matrix]
    exact matrix_after _ _ _ ok

private theorem response_after (U V N G X j : PTm n) {t : PTm n}
    (ok : Γ ⊢[PRAAx] fixesLookup W B) (ht : Γ ⊢[PRAAx] lt t G) :
    let Q := fun A => entry (translations W (withSupport A V X j) N G X) t
    Γ ⊢[PRAAx] Q (selected B U N G X) ≐ Q U := by
  intro Q
  have read (A : PTm n) : Γ ⊢[PRAAx] Q A ≐ matrix W (response A t) X N := by
    have e : Γ ⊢[PRAAx] fstT (selected W (withSupport A V X j) N G X) ≐
        translations W (withSupport A V X j) N G X := fst_pair _ _
    refine (entry_congr e.eqSymm (.eqRefl _)).eqTrans
      ((response_at W _ N G X t ht).eqTrans ?_)
    unfold response
    ipra_rw [(template_parts A V X j).andE₁] using [subst_matrix]
  refine (read _).eqTrans (Prf.eqTrans ?_ (read U).eqSymm)
  ipra_rw [response_at B U N G X t ht] using [subst_matrix,TerminalThetaPolynomial.subst_response]
  exact matrix_after _ _ _ ok

theorem attached_after (U V N G X j : PTm n) (ok : Γ ⊢[PRAAx] fixesLookup W B) :
    Γ ⊢[PRAAx] attached W (selected B U N G X) V N G X j ≐ attached W U V N G X j := by
  let J := selected B U N G X
  have read := template_parts (Γ := Γ) J V X j
  have base := template_parts (Γ := Γ) U V X j
  change Γ ⊢[PRAAx] selected W (withSupport J V X j) N G X ≐ selected W (withSupport U V X j) N G X
  unfold selected
  refine Common.congrPairT ?_ (Common.congrPairT ?_ ?_)
  · apply list_ext
    unfold sameList
    ipra_enter [ht] with [ok] using [J,subst_fixesLookup,subst_translations,subst_withSupport,
      subst_selected,subst_entry,subst_matrix]
    exact response_after _ _ _ _ _ _ ok ht
  · ipra_rw [read.andE₂.andE₂,base.andE₂.andE₂] using [subst_matrix,subst_support]
  · have eq : Γ ⊢[PRAAx] group J ≐ matrix B (group U) G one := (snd_pair _ _).sndE
    ipra_rw [read.andE₂.andE₁.eqTrans eq,base.andE₂.andE₁] using [subst_matrix,subst_group]
    exact matrix_after _ _ _ ok

#print axioms direct_after
#print axioms attached_after

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
