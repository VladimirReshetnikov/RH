import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalLocalPrimeGain
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPlaceWeights
import IPRADerivations.Core.BinderTactics

/-! Read the local gain at the original weighted place. Each partner
is the product by the negative prime power in the unit group, using
the identity element when that power is not a unit. The weights use
the selected list of places and the original two cutoffs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeGain

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Signum (sg)
open PrimeRemainderPlaceWeights (placeCutoff placeWeight place_weight_bounds)
open TerminalLocalPrimeGain (row zero_at_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original partner action reads the class of (-p^e), with the
identity class as the fallback. -/
def partner (Q p e τ : PTm n) :=
  let q := pw p e
  let unit := eqb (gcd q Q) one
  rem (τ*(unit*monus Q (rem q Q)+monus one unit)) Q

private def visit : PTm 2 :=
  eqb (entry (fstT (var 1)) (var 0)) (sndT (var 1))

def selected (places τ : PTm n) :=
  sg (ap2 (sumF visit) (length places) (pairT places τ))

def gainRow (d p e Q places x N b Y τ : PTm n) :=
  let W := placeWeight (selected places (partner Q p e τ)) x N b
  row d p e Y W (fact N)

private theorem cutoff_le (member x N : PTm n) (h : Γ ⊢[PRAAx] le x N) :
    Γ ⊢[PRAAx] le (placeCutoff member x N) N := by
  refine .orE (eq_or_ne member one) ?_ ?_
  · ipra_branch chosen with [small := h]
    unfold placeCutoff
    ipra_rw [eqb_of_eq chosen,monus_self]
    exact le_congr (by ipra_ring) (.eqRefl _) small
  · ipra_branch other
    unfold placeCutoff
    ipra_rw [eqb_of_ne other,monus_zero]
    ipra_le!

/-- A prime-power exponent beyond the computed finite length has
zero gain at either original place weight. -/
theorem original_zero (d p e Q places x N b Y τ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) (large : Γ ⊢[PRAAx] le (binaryLength N) e) :
    Γ ⊢[PRAAx] gainRow d p e Q places x N b Y τ ≐ zero := by
  let m := selected places (partner Q p e τ)
  let W := placeWeight m x N b
  have weights := place_weight_bounds m Q x N b hQ hx hN hb div
  have cap : Γ ⊢[PRAAx] le Y (N*W) := le_trans hY
    (le_congr weights.andE₂.andE₂.andE₂ (.eqRefl _)
      (mul_le_mul_right W (cutoff_le m x N hN)))
  exact zero_at_exponent d p e Y W (fact N) N hp cap large

#print axioms original_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeGain
