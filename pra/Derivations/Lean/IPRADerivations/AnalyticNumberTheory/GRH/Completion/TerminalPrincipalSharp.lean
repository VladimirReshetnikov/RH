import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalParityCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalCofinal

/-! The uniform constant 8/3 comes from the extremal geometric sum at p=2.
Keeping the lower bound on p as an input gives the smaller constants
2u²/(u²−1) when p is at least u. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (totalPlaceCount cutoffWithPlaces)
open TerminalGainCofinalSource (data)
open TerminalGainCofinalPlaces (fibre_read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parity_uniform (p X F u : PTm n)
    (hu : Γ ⊢[PRAAx] le two u) (hp : Γ ⊢[PRAAx] le u p)
    (h : Γ ⊢[PRAAx] le (monus p one*(p+one)*X) (two*p*F)) :
    Γ ⊢[PRAAx] le (monus u one*(u+one)*p*X) (two*(u*u)*F) := by
  have up := le_trans Common.one_le_two hu
  have pp := le_trans up hp
  have su := eq_add_of_le up
  have sp := eq_add_of_le pp
  apply Common.mul_cancel_le pp
  ipra_le 𝔞 (u*u)*sl h + 𝔞 X*sl (Common.mul_le_mul hp hp) with
    𝔞 (p*p*X*(u+one))*natEq su - 𝔞 (u*u*X*(p+one))*natEq sp

theorem principal_sharp (z : SourceData) (p y c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y) :
    Γ ⊢[PRAAx] le (num 3*p*inst2 (principal z) p y)
      (num 8*fact (scalarAt z.far y)*c*(scalarAt z.near y*scalarAt z.base y)) := by
  let F := fact (scalarAt z.far y)*c*(scalarAt z.near y*scalarAt z.base y)
  have gain := principal_parity_at z p y c hp hq read
  have h := parity_uniform p (inst2 (principal z) p y) F two (le_refl _) hp
    (le_congr (.eqRefl _) (by unfold F; ipra_ring) gain)
  have step : Γ ⊢[PRAAx] monus two one ≐ one := by
    have split := eq_add_of_le (Γ := Γ) Common.one_le_two
    ipra_lc -natEq split
  ipra_rw [step] at h
  exact le_congr (by ipra_ring) (by unfold F; ipra_ring) h

theorem cofinal_sharp {Δ : List (Fm PTm 1)} (s : Inputs) (x t B P p : PTm 1)
    (hp : Δ ⊢[PRAAx] le two p) (hq : Δ ⊢[PRAAx] le two s.leftModulus) :
    let z := data s x t B P
    Δ ⊢[PRAAx] le (num 3*p*inst2 (principal z) p (var 0))
      (num 8*fact z.far*totalPlaceCount x*(z.near*z.base)) := by
  intro z
  have gain := principal_sharp z p (var 0) (totalPlaceCount x) hp
  simp only [at_variable] at gain
  exact gain hq (fibre_read s.leftModulus x)

#print axioms parity_uniform
#print axioms principal_sharp
#print axioms cofinal_sharp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
