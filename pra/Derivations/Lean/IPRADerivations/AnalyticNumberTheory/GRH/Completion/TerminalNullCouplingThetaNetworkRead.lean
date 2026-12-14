import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedJet

/-! # Read an observed exponent with one corrected prefactor

Use the network projection before selecting a word. The corrected
prefactor works for every word and every coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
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

def networkWords (a : FamilyNetwork n) (b D I C d R S U V W Λ A : PTm n) :=
  let X := MonicBasis.basis (pw a.p (d+d)) D one
  let E := networkResidual a b D I d R S V Λ A
  correctedWords a.p (d+d) D R S X U C d (volume a.Q b a.m) W E

theorem network_read (a : FamilyNetwork n) (b D I C d R S U V W Λ A j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hs : Γ ⊢[PRAAx] scales a.p D I C)
    (proj : Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ A) :
    let X := MonicBasis.basis (pw a.p (d+d)) D one
    let J := normalizedRead a.p D d (volume a.Q b a.m) D R S X V
    let W' := networkWords a b D I C d R S U V W Λ A
    Γ ⊢[PRAAx] J (sourceJet a b d D R S W A) j l ≐
      J (exponentialJet a b d D R S X W' Λ) j l := by
  intro X J W'
  let E := networkResidual a b D I d R S V Λ A
  have lift := network_lift a b D I d R S U V W Λ A hp perm proj
  dsimp only at lift
  ipra_rcases lift as ⟨hD,hR,root,_,low,eq⟩
  have hq := proj.andE₁.andE₂.andE₁
  refine (normalized_read_congr _ _ _ _ _ _ _ _ _ _ _ _ _ eq.eqSymm).eqTrans ?_
  exact word_transfer_read a b D I C d D R S X U V W Λ E j l hp perm hs hq hD hR root low

variable {M : PRAModel} {x : M.V}

theorem network_coefficient (a : FamilyNetwork 1) (gen : Generated M x)
    (b D I C d R S U V W Λ A j l : PTm 1)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (proj : networkProjection a b D I d R S U V Λ A ∈ theory M x)
    (hj : degreeWord d (volume a.Q b a.m) j d ∈ theory M x) (hl : lt l D ∈ theory M x) :
    let X := MonicBasis.basis (pw a.p (d+d)) D one
    let W' := networkWords a b D I C d R S U V W Λ A
    (normalizedRead a.p D d (volume a.Q b a.m) D R S X V (sourceJet a b d D R S W A) j l ≐
      coefficient a b D d D R S X V W' Λ j l) ∈ theory M x := by
  intro X W'
  have ctx := prepend hp (prepend perm (prepend hs (prepend proj (by simp [Uses] : Uses (theory M x) []))))
  have data : _ ⊢[PRAAx] networkProjection a b D I d R S U V Λ A := item ctx 3
  have bound := network_lift a b D I d R S U V W Λ A (item ctx 0) (item ctx 1) data
  have read := word_exponential_read a gen b D d D R S X V W' Λ hp perm
    (close (maximal M x) ctx data.andE₁.andE₂.andE₁)
    (close (maximal M x) ctx bound.andE₁) (close (maximal M x) ctx bound.andE₂.andE₁) j l hj hl
  have eq := close (maximal M x) ctx (network_read a b D I C d R S U V W Λ A j l
    (item ctx 0) (item ctx 1) (item ctx 2) data)
  have both := prepend eq (prepend read (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) both ((item both 0).eqTrans (item both 1))

#print axioms network_read
#print axioms network_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
