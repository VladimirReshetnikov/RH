import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceWalk

/-! The first-vector test and existence of a monic walk equation are equivalent for the charged operator. Reverse the coefficient list and keep integrality through both normalizations. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalLatticeBlocks (ascending integral_ascending satisfiesMonic)
open TerminalLatticeSpan (monic subst_monic)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalIndexedMatrix (lift)
open TerminalIndexSplit (vectorWitness vector_witness subst_vectorWitness)
open TerminalLatticeCyclic (vectorEquation)
open RationalGaussianEmbedding (scalarOne)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (chargedAction charged_vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted (p C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p C m) :
    Γ ⊢[PRAAx] coefficients p scalarOne C m := by
  unfold coefficients
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,TerminalLocalCoefficient.subst_coefficients]
  exact TerminalWeightedLocal.ordinary _ _ hp (TerminalLocalCoefficient.get _ _ _ _ h hi)

theorem reverse_monic (p A C m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] monic p A (unit m) m C) :
    Γ ⊢[PRAAx] coefficients p scalarOne (ascending C m) m ⋏
      vectorEquation (ascending C m) (lift A m) m :=
  .andI (weighted _ _ _ hp (integral_ascending _ _ _ hp (weighted _ _ _ hp h.andE₁)))
    (from_walk _ _ _ hm h.andE₂)

theorem of_monic (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] satisfiesMonic p A m) :
    Γ ⊢[PRAAx] vectorWitness p A m := by
  unfold satisfiesMonic at h
  ipra_obtain q := h with [hp,hm] using [Fermat.subst_prime,subst_vectorWitness]
  have e := reverse_monic _ _ _ _ hp hm q
  exact vector_witness _ _ _ _ e.andE₁ e.andE₂

theorem charged_iff (s : SourceData) (τ h r : PTm 1) (a : Data 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) :
    let A := chargedAction s τ h r a p x
    let m := scalarAt a.degree x
    Γ ⊢[PRAAx] Fm.iff (vectorWitness p A m) (satisfiesMonic p A m) := by
  intro A m
  exact .andI (.impI (charged_vector s τ h r a p x hp.wk hm.wk .hyp0))
    (.impI (of_monic _ _ _ hp.wk hm.wk .hyp0))

#print axioms weighted
#print axioms reverse_monic
#print axioms of_monic
#print axioms charged_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
