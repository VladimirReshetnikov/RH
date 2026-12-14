import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContribution

/-! Read the contribution of an admissible ordered list directly from
its tag. The decoded lists need only agree up to the declared length. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open TerminalRowMultiplicity (subst_digitRows)
open TerminalFillingKronecker (labelRange substitutedExponent)
open MinorSubst (degreeWord volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem term_tag (a : FamilyNetwork n) (b D d F R S X V W Λ j l L A B z k : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hz : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) z k)
    (h : Γ ⊢[PRAAx] couplingTotal a.p (chosenExponents a.edges A L) B L + k ≐ d) :
    let U := volume a.Q b a.m
    let i := tag a.r d U L (substitutedExponent A a.r L) (substitutedExponent B d L) z
    Γ ⊢[PRAAx] term a b D d F R S X V W Λ j l i ≐ contribution a b D d F R S X V W Λ j l L A B z := by
  intro U i
  have e := encode a.p a.r d U a.edges L A B z k hp ha hz h
  have valid := e.andE₂.andE₂
  have inv := untag a.r d U L _ _ z e.andE₁ valid.andE₁ valid.andE₂.andE₁ e.andE₂.andE₁
  have hb := power_range a.p d a.edges L A B k hp h
  refine .eqTrans ?_ (contribution_congr a b D d F R S X V W Λ j l L _ _ A B z
    (list_encoding _ _ _ ha).andE₂ (list_encoding _ _ _ hb).andE₂)
  dsimp only [term,edgeList,powerList,contribution,sourceWords]
  ipra_rw [inv.andE₁,inv.andE₂.andE₁,inv.andE₂.andE₂.andE₁,inv.andE₂.andE₂.andE₂]
    using [subst_expWeight,subst_entry,subst_localNumerator,subst_factor,subst_digitRows,
      subst_wordFrequency,subst_product,subst_couplingWords,subst_single]

#print axioms term_tag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
