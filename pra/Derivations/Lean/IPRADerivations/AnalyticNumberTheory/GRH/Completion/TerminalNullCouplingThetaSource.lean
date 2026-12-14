import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComparison

/-! Recover the untwisted local comparison without any free source plan, including degree zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open HeckeColengthResidueSums (scalarVector)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem local_of_comparison (g : Generated M x) (b D d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (h : comparison a (theory M x) b D d G) :
    localSource a (theory M x) b D d G := by
  obtain ⟨hi,positive⟩ := h
  have nil : Uses (theory M x) [] := by simp [Uses]
  have c := prepend hp nil
  have fits (F R S V W Λ : PTm 1) :=
    close (maximal M x) c (plan_fits a b d F R S V W Λ (item c 0))
  by_cases hd : le one d ∈ theory M x
  · obtain ⟨F,R,S,X,U,V,W,Λ,hF,hR,root,inv,rows⟩ := positive hd
    exact ⟨plan a b d F R S V W Λ,F,R,S,X,fits F R S V W Λ,
      local_rows a g b D d F R S X V W Λ G hi rows,fun _ => ⟨hF,hR,U,V,root,inv⟩⟩
  -- At degree zero take a zero-dimensional module. Only integrality remains.
  refine ⟨plan a b d zero zero zero zero zero zero,zero,zero,zero,zero,
    fits zero zero zero zero zero zero,local_rows a g _ _ _ _ _ _ _ _ _ _ G hi ?_,
    fun h => (hd h).elim⟩
  intro j l _ hl
  have t := prepend hl nil
  exact close (maximal M x) t (lt_irrefl zero _ (lt_of_le_of_lt (zero_le l) (item t 0)))

#print axioms local_of_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
