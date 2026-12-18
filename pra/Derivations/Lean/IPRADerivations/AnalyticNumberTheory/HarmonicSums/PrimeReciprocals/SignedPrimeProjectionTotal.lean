import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductWeightedBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionWeighted

/-! # A total valuation test with unrestricted target dimension

The whole signed sum may be bounded directly. Alternatively split
the clearing weight c among the selected rows in fractional shares.
A row of nonpositive valuation need consume no share. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_scale_cancel)
open PrimePowerDyadic (fits numerator le_cap fits_per_factor fits_weighted)
open Primes (prime)
open RationalProductValues (bounded bounded_total shares fractional_shares)
open RationalTriangularDeterminant (diagCellBody)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m S a b l r v z d R : PTm n}

def totalBound (p m S a b l r v z : PTm n) :=
  zle (ZT.ofNat (r*pw two p)*RationalProductValues.total diagCellBody p m S)
    (ZT.ofNat (numerator p a b l r v z))

theorem total_of_fits (cost : Γ ⊢[PRAAx] bounded diagCellBody p m S d R)
    (h : Γ ⊢[PRAAx] fits p a b l r v z m d R) :
    Γ ⊢[PRAAx] totalBound p m S a b l r v z := by
  unfold totalBound
  apply zle_scale_cancel h.andE₂.andE₁
  ipra_zle 𝔞 (r*pw two p)*zsl (bounded_total cost) + sl h.andE₂.andE₂

theorem total_of_shares {g : PTm 2} {y M : PTm n}
    (hm : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le (ap2 (sumF g) m y) (M*z))
    (h : Γ ⊢[PRAAx] shares diagCellBody g p m S y (M*(r*pw two p))
      ((l*val p a + r*val p b)*pw two p + r*v)) :
    Γ ⊢[PRAAx] totalBound p m S a b l r v z :=
  fractional_shares hm hc h

variable {Δ : List (Fm PTm 1)} {Q : Projection 2} {F : FlagData 2} {X w : PTm 2}
  {N A B L k u c : PTm 1}

def totalFlags (Q : Projection 2) (N A B L k u c : PTm 1) (F : FlagData 2) (X : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let p := var 0
    let P := Q.atEntry (fstT (var 1)) (pairT p (sndT (var 1)))
    P.setup p ⋏ P.ambientSource p F X ⋏ totalBound p P.k F.S
      (Syn.shift A) (Syn.shift B) (Syn.shift L) (Syn.shift k) (Syn.shift u) (Syn.shift c))

theorem total_of_ambient (hk : Δ ⊢[PRAAx] le one k)
    (h : Δ ⊢[PRAAx] Q.ambientFlags N A B L k u c F X) :
    Δ ⊢[PRAAx] Q.totalFlags N A B L k u c F X := by
  unfold totalFlags
  ipra_enter [hn,hp] with [hk]
  have t := (h.allOpen.wk.wk.impE hn).impE hp
  exact .andI t.andE₁ (.andI t.andE₂.andE₁ (total_of_fits t.andE₂.andE₂.andE₂
    (fits_per_factor _ _ _ _ _ hk t.andE₂.andE₂.andE₁)))

theorem total_of_weighted (hk : Δ ⊢[PRAAx] le one k)
    (h : Δ ⊢[PRAAx] Q.weightedFlags N A B L k u c F X w) :
    Δ ⊢[PRAAx] Q.totalFlags N A B L k u c F X := by
  unfold totalFlags
  ipra_enter [hn,hp] with [hk]
  have t := (h.allOpen.wk.wk.impE hn).impE hp
  have b := t.andE₂.andE₂
  exact .andI t.andE₁ (.andI t.andE₂.andE₁ (total_of_fits b.andE₂.andE₂
    (fits_weighted _ _ _ _ _ hk b.andE₁ b.andE₂.andE₁)))

theorem capped_of_total (hk : Δ ⊢[PRAAx] le one k)
    (h : Δ ⊢[PRAAx] Q.totalFlags N A B L k u c F X) :
    Δ ⊢[PRAAx] Q.cappedOperators N A B L k u c (Q.flagEntry (Q.restrictedFlags F)) F.W := by
  unfold cappedOperators
  ipra_enter [hn,hp] with [hk]
  have t := (h.allOpen.wk.wk.impE hn).impE hp
  exact .andI t.andE₁ (clears_of_flag hp (flag_of_ambient hp t.andE₁ t.andE₂.andE₁)
    (le_cap hk t.andE₂.andE₂))

#print axioms total_of_shares
#print axioms total_of_ambient
#print axioms total_of_weighted
#print axioms capped_of_total

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
