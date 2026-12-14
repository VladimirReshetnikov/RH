import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTagBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSummand

/-! Evaluate a summand on the stored words without re-encoding their digit lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1830000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open MinorSubst (volume)

theorem term_raw_tag {n : ℕ} {Γ : List (Fm PTm n)} (a : FamilyNetwork n) (b D d F R S X V W Λ j l L E J z : PTm n)
    (hE : Γ ⊢[PRAAx] lt E (span a.r d)) (hJ : Γ ⊢[PRAAx] lt J (span d d))
    (hz : Γ ⊢[PRAAx] lt z (span d (volume a.Q b a.m))) :
    let i := tag a.r d (volume a.Q b a.m) L E J z
    Γ ⊢[PRAAx] term a b D d F R S X V W Λ j l i ≐
      contribution a b D d F R S X V W Λ j l L (digitRows a.r L E) (digitRows d L J) z := by
  intro i
  have inv := untag_span _ _ _ L _ _ _ hE hJ hz
  dsimp only [term,edgeList,powerList,contribution,sourceWords]
  ipra_rw [inv.andE₁,inv.andE₂.andE₁,inv.andE₂.andE₂.andE₁,inv.andE₂.andE₂.andE₂]
    using [subst_expWeight,subst_entry,subst_localNumerator,subst_factor,subst_digitRows,
      subst_wordFrequency,subst_product,subst_couplingWords,subst_single]

variable {Γ : List (Fm PTm 1)}
variable (a : FamilyNetwork 1) (b D d F R S X V W Λ j l : PTm 1)

theorem summand_on (i : PTm 1)
    (h : let U := volume a.Q b a.m
         Γ ⊢[PRAAx] valid a.p a.r d U a.edges (blocks a.r d U i) (labels a.r d U i)
           (powers a.r d U i) (letter d U i)) :
    Γ ⊢[PRAAx] summand a b D d F R S X V W Λ j l i ≐ term a b D d F R S X V W Λ j l i := by
  have onTest := test_of_valid _ _ _ _ _ _ _ _ _ h
  exact (direct_at a b D d F R S X V W Λ j l i).eqTrans
    ((congrMul (sg_of_ne onTest) (.eqRefl _)).eqTrans (one_mul _))

theorem summand_tag (L E J z : PTm 1)
    (hE : Γ ⊢[PRAAx] lt E (span a.r d)) (hJ : Γ ⊢[PRAAx] lt J (span d d))
    (hz : Γ ⊢[PRAAx] lt z (span d (volume a.Q b a.m)))
    (v : Γ ⊢[PRAAx] valid a.p a.r d (volume a.Q b a.m) a.edges L E J z) :
    let i := tag a.r d (volume a.Q b a.m) L E J z
    Γ ⊢[PRAAx] summand a b D d F R S X V W Λ j l i ≐
      contribution a b D d F R S X V W Λ j l L (digitRows a.r L E) (digitRows d L J) z := by
  intro i
  have h := (valid_tag_iff a.p a.r d _ a.edges L E J z hE hJ hz).iffMpr v
  exact (summand_on a b D d F R S X V W Λ j l i h).eqTrans
    (term_raw_tag a b D d F R S X V W Λ j l L E J z hE hJ hz)

theorem summand_tag_off (L E J z : PTm 1)
    (hE : Γ ⊢[PRAAx] lt E (span a.r d)) (hJ : Γ ⊢[PRAAx] lt J (span d d))
    (hz : Γ ⊢[PRAAx] lt z (span d (volume a.Q b a.m)))
    (v : Γ ⊢[PRAAx] neg (valid a.p a.r d (volume a.Q b a.m) a.edges L E J z)) :
    let i := tag a.r d (volume a.Q b a.m) L E J z
    Γ ⊢[PRAAx] summand a b D d F R S X V W Λ j l i ≐ zero := by
  intro i
  have eq := valid_tag_iff a.p a.r d _ a.edges L E J z hE hJ hz
  exact summand_off a b D d F R S X V W Λ j l i (.impI (v.wk.impE (eq.wk.iffMp .hyp0)))

#print axioms term_raw_tag
#print axioms summand_on
#print axioms summand_tag
#print axioms summand_tag_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
