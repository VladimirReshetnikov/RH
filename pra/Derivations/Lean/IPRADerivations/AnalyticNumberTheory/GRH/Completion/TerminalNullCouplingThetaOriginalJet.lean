import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaExponentialRead

/-! Reduce theta comparison to a single uncorrected jet in each positive degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

/-- Data to be established by the CM calculation. The integrality clause also
covers degree zero. The local presentation, prefactor, coupling and residual
are fixed before either the word or the coordinate is chosen. -/
def originalJet (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b D I d : PTm 1) (G : PTm 2) : Prop :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ F R S X U V W Λ E : PTm 1,
    let Y := perturbedJet a b I d F R S X W Λ E
    le one F ∈ Ω ∧ lt R (pw q F) ∈ Ω ∧
    (monicPower q F R S X D ≐ scalarVector q F a.p U) ∈ Ω ∧
    (monicMul q F R S U V ≐ unit (monicPacket q F R S)) ∈ Ω ∧
    wordLow d L q F E two ∈ Ω ∧
    ∀ j l : PTm 1, word j → lt l F ∈ Ω →
      (normalizedRead a.p D d L F R S X V Y j l ≐
        entry (target a.p d F R S (inst2 G j (var 0))) l) ∈ Ω)

theorem comparison_of_original_jet (a : FamilyNetwork 1) (gen : Generated M x)
    (b D I C d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (jet : originalJet a (theory M x) b D I d G) :
    comparison a (theory M x) b D d G := by
  refine comparison_of_jet a b D I C d G hp perm hs jet.1 ?_ ?_
  · intro hd
    obtain ⟨F,R,S,X,U,V,W,Λ,E,data⟩ := jet.2 hd
    have ctx := prepend hp (prepend hd (by simp [Uses] : Uses (theory M x) []))
    have hq := close (maximal M x) ctx (double_precision a.p d (item ctx 0) (item ctx 1)).andE₁
    exact ⟨F,R,S,X,U,V,W,Λ,E,hq,data⟩
  · intro F R S X V W Λ _ hq hF hR
    exact word_exponential_read a gen b D d F R S X V W Λ hp perm hq hF hR

#print axioms comparison_of_original_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
