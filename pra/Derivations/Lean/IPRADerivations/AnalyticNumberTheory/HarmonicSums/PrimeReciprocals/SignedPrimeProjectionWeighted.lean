import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionAmbient

/-! # A rank factor on the defect contribution

Allow each prime and each projection a different weight w ≥ 1.
Only the local defect is multiplied by w. A clearing weight of at
least w times the target dimension covers the total cost. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalProductValues (bounded)
open RationalTriangularDeterminant (diagCellBody)
open Valuation (val)

namespace PrimePowerDyadic

variable {n : ℕ} {Γ : List (Fm PTm n)} {k m w c : PTm n}

def weightedLoss (p A B L k u w : PTm n) :=
  (w*L*val p A + k*val p B)*pw two p + k*u

theorem fits_weighted (p A B L u : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hw : Γ ⊢[PRAAx] le one w) (hc : Γ ⊢[PRAAx] le (m*w) c) :
    Γ ⊢[PRAAx] fits p A B L k u c m (k*pw two p) (weightedLoss p A B L k u w) := by
  have hm : Γ ⊢[PRAAx] le m c := by ipra_le 𝔞 m*sl hw + sl hc
  refine .andI hk (.andI (Common.one_le_mul _ _ hk (pw_one_le Common.one_le_two _)) ?_)
  unfold numerator weightedLoss
  ipra_le 𝔞 (k*pw two p*L*val p A*pw two p)*sl hc +
    𝔞 (k*pw two p*(k*val p B*pw two p+k*u))*sl hm

#print axioms fits_weighted

end PrimePowerDyadic

namespace SignedPrimeHeight.Projection

open PrimePowerDyadic (weightedLoss fits_weighted)

variable {Γ : List (Fm PTm 1)} {Q : Projection 2} {F : FlagData 2} {X w : PTm 2}
  {N A B L k u c : PTm 1}

def weightedFlags (Q : Projection 2) (N A B L k u c : PTm 1) (F : FlagData 2) (X w : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let p := var 0
    let P := Q.atEntry (fstT (var 1)) (pairT p (sndT (var 1)))
    let R := weightedLoss p (Syn.shift A) (Syn.shift B) (Syn.shift L)
      (Syn.shift k) (Syn.shift u) w
    P.setup p ⋏ P.ambientSource p F X ⋏ le one w ⋏ le (P.k*w) (Syn.shift c) ⋏
      bounded diagCellBody p P.k F.S (Syn.shift k*pw two p) R)

theorem capped_of_weighted (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] Q.weightedFlags N A B L k u c F X w) :
    Γ ⊢[PRAAx] Q.cappedOperators N A B L k u c (Q.flagEntry (Q.restrictedFlags F)) F.W := by
  unfold cappedOperators
  ipra_enter [hn,hp] with [hk]
  have t := (h.allOpen.wk.wk.impE hn).impE hp
  have a := flag_of_ambient hp t.andE₁ t.andE₂.andE₁
  have b := t.andE₂.andE₂
  exact .andI t.andE₁ (clears_of_diagonal hp a b.andE₂.andE₂
    (fits_weighted _ _ _ _ _ hk b.andE₁ b.andE₂.andE₁))

#print axioms capped_of_weighted

end SignedPrimeHeight.Projection

end LeanProofs.IPRA.AnalyticNumberTheory
