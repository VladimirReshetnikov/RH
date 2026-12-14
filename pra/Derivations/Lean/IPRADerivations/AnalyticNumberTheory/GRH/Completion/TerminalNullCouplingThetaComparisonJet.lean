import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWordRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComparison

/-! Reduce comparison to the original normalized jet and the finite expansion.
The same correction serves every word and every algebra coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

/-- The finite coefficient calculation still required after moving the residual.
This statement makes no reference to the original coefficient program G. -/
def exponentialRead (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b D d F R S X V W Λ : PTm 1) :=
  let L := volume a.Q b a.m
  let Y := exponentialJet a b d F R S X W Λ
  ∀ j l : PTm 1, degreeWord d L j d ∈ Ω → lt l F ∈ Ω →
    (normalizedRead a.p D d L F R S X V Y j l ≐ coefficient a b D d F R S X V W Λ j l) ∈ Ω

/-- The positive-degree data are shared. The universal integrality
requirement also applies to degree zero. -/
theorem comparison_of_jet (a : FamilyNetwork 1) (b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (hi : ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      integral a.p (multiply (natCode (pw a.p (d+d))) (inst2 G j (var 0))) ∈ theory M x)
    (positive : le one d ∈ theory M x →
      ∃ F R S X U V W Λ E : PTm 1,
        let q := pw a.p (d+d)
        let L := volume a.Q b a.m
        let Y := perturbedJet a b I d F R S X W Λ E
        le two q ∈ theory M x ∧ le one F ∈ theory M x ∧ lt R (pw q F) ∈ theory M x ∧
        (monicPower q F R S X D ≐ scalarVector q F a.p U) ∈ theory M x ∧
        (monicMul q F R S U V ≐ unit (monicPacket q F R S)) ∈ theory M x ∧
        wordLow d L q F E two ∈ theory M x ∧
        ∀ j l : PTm 1, degreeWord d L j d ∈ theory M x → lt l F ∈ theory M x →
          (normalizedRead a.p D d L F R S X V Y j l ≐
            entry (target a.p d F R S (inst2 G j (var 0))) l) ∈ theory M x)
    (expand : ∀ F R S X V W Λ : PTm 1, le one d ∈ theory M x →
      le two (pw a.p (d+d)) ∈ theory M x → le one F ∈ theory M x →
      lt R (pw (pw a.p (d+d)) F) ∈ theory M x →
      exponentialRead a (theory M x) b D d F R S X V W Λ) :
    comparison a (theory M x) b D d G := by
  refine ⟨hi, ?_⟩
  intro hd
  obtain ⟨F,R,S,X,U,V,W,Λ,E,hq,hF,hR,root,inv,low,orig⟩ := positive hd
  let W' := correctedWords a.p (d+d) F R S X U C d (volume a.Q b a.m) W E
  refine ⟨F,R,S,X,U,V,W',Λ,hF,hR,root,inv,?_⟩
  intro j l hj hl
  have read := expand F R S X V W' Λ hd hq hF hR j l hj hl
  have nil : Uses (theory M x) [] := by simp [Uses]
  have h := prepend hp (prepend perm (prepend hs (prepend hq (prepend hF (prepend hR
    (prepend root (prepend low (prepend read (prepend (orig j l hj hl) nil)))))))))
  apply close (maximal M x) h
  have tr := word_transfer_read a b D I C d F R S X U V W Λ E j l
    (item h 0) (item h 1) (item h 2) (item h 3) (item h 4) (item h 5) (item h 6) (item h 7)
  exact (item h 8).eqSymm.eqTrans (tr.eqSymm.eqTrans (item h 9))

#print axioms comparison_of_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
