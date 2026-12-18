import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionFlags

/-! # A uniform loss per selected eigenvalue

When the clearing weight covers the dimension, it suffices to pay
L/k · vₚ(A) + vₚ(B) + u/2ᵖ for each selected diagonal entry. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open PrimePowerDyadic (fits_per_factor)
open Primes (prime)
open RationalProductValues (bounded)
open RationalTriangularDeterminant (diagCellBody)
open Valuation (val)

variable {Γ : List (Fm PTm 1)} {Q : Projection 2} {F : FlagData 2}
  {N A B L k u c : PTm 1}

def uniformFlags (Q : Projection 2) (N A B L k u c : PTm 1) (F : FlagData 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let p := var 0
    let P := Q.atEntry (fstT (var 1)) (pairT p (sndT (var 1)))
    let r := Syn.shift k
    let R := (Syn.shift L*val p (Syn.shift A) + r*val p (Syn.shift B))*pw two p + r*Syn.shift u
    P.setup p ⋏ P.flagSource p F ⋏ le P.k (Syn.shift c) ⋏
      bounded diagCellBody p P.k F.S (r*pw two p) R)

theorem capped_of_uniform (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] Q.uniformFlags N A B L k u c F) :
    Γ ⊢[PRAAx] Q.cappedOperators N A B L k u c (Q.flagEntry F) F.W := by
  unfold cappedOperators
  ipra_enter [hn,hp] with [hk]
  have t := (h.allOpen.wk.wk.impE hn).impE hp
  exact .andI t.andE₁ (clears_of_diagonal hp t.andE₂.andE₁ t.andE₂.andE₂.andE₂
    (fits_per_factor _ _ _ _ _ hk t.andE₂.andE₂.andE₁))

#print axioms capped_of_uniform

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
