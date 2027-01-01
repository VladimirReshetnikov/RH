import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPacketRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalClassResponses
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Agreement of a selected projected coordinate

Two response tables may have different widths. On their common selected
prefix the same support weights and marked coefficients are used. Thus
only the observations at the requested coordinate need to agree. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.Table (cell table table_lookup)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrincipalSlots (groupSize markedWeight markedParameter)
open TerminalCoefficientColumn (column selected_packet supportProduct supportSum support_product_at translate_sum)
open TerminalGeneratorCoordinate (data subst_projected term_at)
open TerminalGeneratorProjection (target)

variable {M : PRAModel} {z : M.V} {Γ : List (Fm PTm 1)}
  {h j c k k' r m i x a X R R' : PTm 1}

theorem shared_selected (x R S m : PTm 1)
    (hh : Γ ⊢[PRAAx] lt h c) (hr : Γ ⊢[PRAAx] le r k) (sel : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (sharedPackets x R S m c k r) h j ≐ markedPacket x (cell R h j) S m := by
  have e : Γ ⊢[PRAAx] cell (table (var 2) c k S) h j ≐ S :=
    table_lookup (var 2) c k S h j hh (le_trans sel hr)
  exact (selected_packet markedWeight R (table (var 2) c k S) m (groupSize x)
    (inst1 markedParameter x) hh hr sel).eqTrans
    (Common.congrPairT (.eqRefl _) (Common.congrPairT e (.eqRefl _)))

theorem marked_packet_sum (x R S m i t a X : PTm 1) :
    Γ ⊢[PRAAx] TerminalGeneratorTranslate.sum (markedPacket x R S m) m i t a X ≐
      supportSum (entry R t) S m i a X :=
  translate_sum (U := markedPacket x R S m) (t := t) m i a X
    (entry_congr (fst_pair _ _) (.eqRefl t))
    (snd_pair R (pairT S (column markedWeight m (groupSize x) (inst1 markedParameter x)))).fstE

theorem support_sum_agree (S : PTm 1) (gen : Generated M z)
    (read : ∀ u, lt u X ∈ theory M z →
      (target (cell R u a) m i ≐ target (cell R' u a) m i) ∈ theory M z) :
    (supportSum R S m i a X ≐ supportSum R' S m i a X) ∈ theory M z := by
  have same : termsEqual supportProduct supportProduct X
      (pairT (pairT R S) (pairT (pairT m i) a))
      (pairT (pairT R' S) (pairT (pairT m i) a)) ∈ theory M z := by
    unfold termsEqual
    ipra_model_enter gen [u,hu] using [Fm.subst_eq,subst_inst2]
    ipra_derive [e := read u hu]
    exact (support_product_at R S m i a u).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
      (support_product_at R' S m i a u).eqSymm)
  ipra_derive [same]
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ same

theorem same_observation (S : PTm 1) (gen : Generated M z)
    (hh : lt h c ∈ theory M z) (hr : le r k ∈ theory M z) (hr' : le r k' ∈ theory M z)
    (sel : lt j r ∈ theory M z) (hi : lt i m ∈ theory M z)
    (read : ∀ t, lt t (groupSize x) ∈ theory M z → ∀ u, lt u X ∈ theory M z →
      (target (cell (entry (cell R h j) t) u a) m i ≐
        target (cell (entry (cell R' h j) t) u a) m i) ∈ theory M z) :
    (TerminalGeneratorCoordinate.projected (cell (sharedPackets x R S m c k r) h j)
        m i a (groupSize x) X ≐
      TerminalGeneratorCoordinate.projected (cell (sharedPackets x R' S m c k' r) h j)
        m i a (groupSize x) X) ∈ theory M z := by
  let U := markedPacket x (cell R h j) S m
  let V := markedPacket x (cell R' h j) S m
  have same : termsEqual TerminalGeneratorCoordinate.body TerminalGeneratorCoordinate.body
      (groupSize x) (data U m i a X) (data V m i a X) ∈ theory M z := by
    unfold termsEqual
    ipra_model_enter gen [t,ht] using [Fm.subst_eq,subst_inst2]
    ipra_derive [e := support_sum_agree S gen (read t ht),p := marked_packet_at (cell R h j) S ht hi,
      q := marked_packet_at (cell R' h j) S ht hi]
    have v := (marked_packet_sum x (cell R h j) S m i t a X).eqTrans
      (e.eqTrans (marked_packet_sum x (cell R' h j) S m i t a X).eqSymm)
    exact (term_at U m i a X t).eqTrans ((qmul_congr v (p.eqTrans q.eqSymm)).eqTrans
      (term_at V m i a X t).eqSymm)
  ipra_derive [hh,hr,hr',sel,same]
  ipra_rw [shared_selected x R S m hh hr sel,shared_selected x R' S m hh hr' sel] using [subst_projected]
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ same

#print axioms shared_selected
#print axioms marked_packet_sum
#print axioms support_sum_agree
#print axioms same_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
