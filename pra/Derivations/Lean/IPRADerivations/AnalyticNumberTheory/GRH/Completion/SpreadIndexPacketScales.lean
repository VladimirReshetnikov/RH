import IPRADerivations.Analysis.Polynomials.Products.RationalAddressBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisScales

/-! # Compute the four packet exponents from the addresses in use

For a primary packet each class supplies one group vector and one
response table per group element. For the auxiliary packets flatten
only the columns starting at the cutoff. The choice of a multiplier
also applies to an empty interval. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAddressScale (exponent weight subst_weight)
open TerminalIndexStack (PacketExponents)
open TerminalThetaPolynomial (group response subst_group subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k j r G : PTm n}

def groupMap : PTm 2 := group (cell (var 1) (var 0) zero)

def responseMap : PTm 2 :=
  let a := fstT (var 1)
  let g := sndT (var 1)
  response (cell a (quo (var 0) g) zero) (rem (var 0) g)

def auxiliaryMap (second : Bool) : PTm 2 :=
  let z := sndT (var 1)
  let b := cell (fstT (var 1)) (quo (var 0) (sndT z)) (fstT z + rem (var 0) (sndT z))
  if second then sndT b else fstT b

def packetScales (p L m P c N k G X r : PTm n) : PacketExponents n :=
  let y := pairT P (pairT r (monus k r))
  ⟨exponent responseMap L m (pairT P G) p (c*G) X N,
    exponent groupMap L m P p c G one,
    exponent (auxiliaryMap false) L m y p (c*monus k r) G N,
    exponent (auxiliaryMap true) L m y p (c*monus k r) G one⟩

theorem response_map (P i : PTm n) (hj : Γ ⊢[PRAAx] lt j G) :
    Γ ⊢[PRAAx] inst2 responseMap (i*G+j) (pairT P G) ≐ response (cell P i zero) j := by
  have a := BlockSum.qr_block (i := i) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)) hj
  ipra_eval [responseMap]
  ipra_rw [a.andE₁,a.andE₂] using [subst_response,subst_cell]

theorem scaled_templates (L m P c N G X k r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let v := packetScales p L m P c N k G X r
    Γ ⊢[PRAAx] templates p (TerminalIndexSplit.scalar p v.response) (TerminalIndexSplit.scalar p v.group) L m P c N G X := by
  change Γ ⊢[PRAAx] templates p (weight responseMap L m (pairT P G) p (c*G) X N)
    (weight groupMap L m P p c G one) L m P c N G X
  unfold templates primaryAction
  ipra_enter [hi] with [hp] using [subst_prime,subst_weight,subst_cell,subst_group,
    subst_response,subst_tableBounds]
  refine .andI ?_ ?_
  · ipra_scope i sh Δ
    have e : Δ ⊢[PRAAx] inst2 groupMap i (sh P) ≐ group (cell (sh P) i zero) := by
      ipra_eval [groupMap]
    ipra_rw [← e] using [subst_tableBounds]
    exact paid_table groupMap _ _ _ _ _ hp hi
  · ipra_enter [hj] with [hp,hi] using [subst_prime,subst_weight,subst_cell,subst_response,
      subst_tableBounds]
    ipra_rw [← response_map _ _ hj] using [subst_tableBounds]
    exact paid_table responseMap _ _ _ _ _ hp (Order.mul_add_lt_mul hi hj)

private theorem offset (hj : Γ ⊢[PRAAx] lt j k) (low : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] lt (monus j r) (monus k r) :=
  le_congr (Common.monus_succ_of_le low) (.eqRefl _)
    (Order.monus_le_of_le_add (le_trans hj (Common.le_add_monus k r)))

theorem auxiliary_map (P i : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (low : Γ ⊢[PRAAx] le r j) :
    let y := pairT P (pairT r (monus k r))
    let t := i*monus k r+monus j r
    Γ ⊢[PRAAx] inst2 (auxiliaryMap false) t y ≐ fstT (cell P i j) ⋏
      inst2 (auxiliaryMap true) t y ≐ sndT (cell P i j) := by
  intro y t
  have h := offset hj low
  have a := BlockSum.qr_block (i := i) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) h)) h
  unfold y t
  refine .andI ?_ ?_ <;> ipra_eval [auxiliaryMap] <;>
    ipra_rw [a.andE₁,a.andE₂,(eq_add_of_le low).eqSymm] using [subst_cell]

theorem scaled_auxiliary (L m P c N k G X r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let v := packetScales p L m P c N k G X r
    Γ ⊢[PRAAx] auxiliaryBand p (TerminalIndexSplit.scalar p v.extraResponse) (TerminalIndexSplit.scalar p v.extraGroup) L m P c N k G r := by
  let y := pairT P (pairT r (monus k r))
  change Γ ⊢[PRAAx] auxiliaryBand p (weight (auxiliaryMap false) L m y p (c*monus k r) G N)
    (weight (auxiliaryMap true) L m y p (c*monus k r) G one) L m P c N k G r
  unfold auxiliaryBand auxiliaryRow auxiliaryBounds y
  ipra_enter [hi,hj,low] with [hp] using [subst_prime,subst_weight,subst_cell,subst_tableBounds]
  ipra_scope [i,j] sh _
  have e := auxiliary_map (sh P) i hj low
  have hit := Order.mul_add_lt_mul hi (offset hj low)
  refine .andI ?_ ?_
  · ipra_rw [← e.andE₁] using [subst_tableBounds]
    exact paid_table (auxiliaryMap false) _ _ _ _ _ hp hit
  · ipra_rw [← e.andE₂] using [subst_tableBounds]
    exact paid_table (auxiliaryMap true) _ _ _ _ _ hp hit

#print axioms scaled_templates
#print axioms scaled_auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
