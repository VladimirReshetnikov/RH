import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelectedWords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordSingle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceIdentity

/-! Enumerate every occurrence of the source monomial times the selected coupling powers. Compute its exact degree and value before the network substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (degreeWord subst_degreeWord)
open MinorSubst (volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exponents of the ordered coupling product times the single source
monomial. The list depends only on the routing, the degree and the source term. -/
def sourceWords (a : FamilyNetwork n) (b d A J L r : PTm n) :=
  let P := couplingWords a.p d a.Q b a.m a.edges a.forward A J L
  product a.p zero zero zero P (single r zero)

theorem subst_sourceWords {m : ℕ} (σ : Fin n → PTm m) (a : FamilyNetwork n)
    (b d A J L r : PTm n) :
    Syn.subst σ (sourceWords a b d A J L r) =
      sourceWords (mapNetwork σ a) (Syn.subst σ b) (Syn.subst σ d) (Syn.subst σ A)
        (Syn.subst σ J) (Syn.subst σ L) (Syn.subst σ r) := by
  simp only [sourceWords,subst_product,subst_couplingWords,subst_single,PTm.subst_zero]
  rfl

theorem source_words (a : FamilyNetwork n) (H b d A J L r k X : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hd : Γ ⊢[PRAAx] couplingTotal a.p (chosenExponents a.edges A L) J L + k ≐ d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) r k) :
    let U := volume a.Q b a.m
    let P := sourceWords a b d A J L r
    Γ ⊢[PRAAx] homogeneous d U P d ⋏ wordValue a.p a.degree a.S H X d U P ≐
      sourceTermValue a H b d A J L r X := by
  intro U P
  have hF := a.positive hp
  have room := le_congr (.eqRefl _) hd (le_refl _)
  have c := coupling_words a.p a.degree a.S H X d a.Q b a.m a.edges a.forward A J L a.inverse a.r
    hp hF perm ha (le_trans (le_add_right _ _) room)
  have m := word_single a.p a.degree a.S H X d U r k hp hF w
  refine .andI ?_ ?_
  · have h := homogeneous_product a.p zero zero zero d U _ _ _ _ c.andE₁ m.andE₁ room
    ipra_rw [hd] at h using [subst_homogeneous]
    exact h
  · exact (word_value_product a.p a.degree a.S H X d U _ _ _ _ hp hF
      c.andE₁ m.andE₁ room zero zero zero).eqTrans (product_congr _ _ _ c.andE₂ m.andE₂)

#print axioms subst_sourceWords
#print axioms source_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
