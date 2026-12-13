import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySite
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative

/-! A replayed rectangular direction table can be contracted against
any matrix of source columns before taking its determinant. The two
inner dimensions may differ, including when the source width is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthMonicWordLift (lift_monic_word_lt)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_dims_assoc_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices equalResidueMatricesDims)
open TerminalJetResidueProducts (equalResidues)
open private equalResidueRow from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixCongruence
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_det_product_assoc (p F S H A B X h k m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftDet p F S H (liftMatrix p F S H (liftMatrix p F S H A B h k m) X h m h) h ≐
      liftDet p F S H (liftMatrix p F S H A (liftMatrix p F S H B X k m h) h k h) h := by
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  refine det_residue_congr _ _ _ _ _ _ (lift_positive p F S H hp) ?_
  unfold equalResidueMatrices equalResidueMatricesDims equalResidueRow equalResidues
  ipra_enter [hi,hj,hl] with [hq,hF] using [subst_liftMatrix,subst_liftPacket,
    subst_cell,subst_entry,width,modulus,pw]
  refine congrAp2 remF ?_ (.eqRefl _)
  exact monic_residue_matrix_product_dims_assoc_at _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hq hF (lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)) hi hj hl

theorem Site.replay_product (s : Site n) (p F S H m J N h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (X : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] liftDet p F S H (liftMatrix p F S H (s.replayedRows p F S H m J N h) X h m h) h ≐
      liftDet p F S H (liftMatrix p F S H s.raw X h m h) h :=
  (lift_det_product_assoc p F S H (s.replayAt p F S H m J N h) s.raw X h h m hp hF).eqTrans
    (s.replay_action p F S H m J N h hp hF _ hh)

#print axioms lift_det_product_assoc
#print axioms Site.replay_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
