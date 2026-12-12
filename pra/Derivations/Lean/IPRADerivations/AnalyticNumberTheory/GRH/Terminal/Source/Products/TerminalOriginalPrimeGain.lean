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
open LeanProofs.IPRA.Signum (sg sg_zero)
open PrimeRemainderPlaceWeights (placeCutoff placeWeight place_weight_bounds)
open TerminalLocalPrimeGain (row zero_at_cutoff zero_at_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original partner action reads the class of (-p^e), with the
identity class as the fallback. -/
def partnerAt (Q j τ : PTm n) :=
  let unit := eqb (gcd j Q) one
  rem (τ*(unit*monus Q (rem j Q)+monus one unit)) Q

def partner (Q p e τ : PTm n) := partnerAt Q (pw p e) τ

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

private theorem weight_cap (member Q x N b Y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    Γ ⊢[PRAAx] le Y (N*placeWeight member x N b) := by
  have weights := place_weight_bounds member Q x N b hQ hx hN hb div
  exact le_trans hY (le_congr weights.andE₂.andE₂.andE₂ (.eqRefl _)
    (mul_le_mul_right _ (cutoff_le member x N hN)))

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
  exact zero_at_exponent d p e Y W (fact N) N hp
    (weight_cap m Q x N b Y hQ hx hN hb div hY) large

theorem zero_at_zero_exponent (d p e Q places x N b Y τ : PTm n)
    (atZero : Γ ⊢[PRAAx] e ≐ zero) :
    Γ ⊢[PRAAx] gainRow d p e Q places x N b Y τ ≐ zero := by
  have vanish := (Common.congrSg atZero).eqTrans sg_zero
  have countZero : Γ ⊢[PRAAx] TerminalLocalPrimeGain.multiplicity d p e ≐ zero := by
    unfold TerminalLocalPrimeGain.multiplicity
    exact (congrMul vanish (.eqRefl _)).eqTrans (zero_mul _)
  exact mul_eq_zero_of_left countZero

/-- Every prime power from the far cutoff onward gives a zero
local gain at either computed partner weight. -/
theorem zero_at_far_power (d p e Q places x N b Y τ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) (far : Γ ⊢[PRAAx] le N (pw p e)) :
    Γ ⊢[PRAAx] gainRow d p e Q places x N b Y τ ≐ zero := by
  let m := selected places (partner Q p e τ)
  let W := placeWeight m x N b
  have vanish := zero_at_cutoff p e Y W (fact N) N hp far
    (weight_cap m Q x N b Y hQ hx hN hb div hY)
  exact mul_eq_zero_of_right vanish

/-- A prime at or above the far cutoff gives zero local gain at
every exponent. -/
theorem zero_after_far (d p e Q places x N b Y τ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) (large : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] gainRow d p e Q places x N b Y τ ≐ zero := by
  refine .orE (zero_or_succ e) (zero_at_zero_exponent _ _ _ _ _ _ _ _ _ _ Prf.hyp0) ?_
  ipra_branch positive with [large,hp,hQ,hx,hN,hb,div,hY]
  have cutPower := le_trans large (le_base_pw (Common.one_le_of_pos positive))
  exact zero_at_far_power d p e Q places x N b Y τ hQ hp hx hN hb div hY cutPower

#print axioms zero_after_far
#print axioms original_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeGain
