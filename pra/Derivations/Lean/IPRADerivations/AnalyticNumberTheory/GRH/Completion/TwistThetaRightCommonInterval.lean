import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! Exact common compact endpoints across all native right-edge columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonInterval

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Fine-grid index of the lower endpoint. The denominator is `E * fineStart C W`. -/
def fineStart (C W : PTm n) : PTm n := fact C * W

def columnStart (C W k : PTm n) : PTm n := quo (fineStart C W) (succ k)

/-- Number of coarse steps between `1/E` and `T` after dilation by `k+1`. -/
def columnLength (C W E T k : PTm n) : PTm n :=
  monus (E*T) one * columnStart C W k

/-- Every column in the prefix has the same dilated compact interval. If
the full source column extends beyond `T*V`, its remaining length is exact. -/
theorem common_interval (C W E T H k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H) :
    let K := succ k
    let S := fineStart C W
    let V := E*S
    let L := columnStart C W k
    let N := columnLength C W E T k
    (Γ ⊢[PRAAx] le one L ⋏ le one N ⋏ (K*L ≐ S) ⋏
      (K*N ≐ monus (E*T) one*S) ⋏ (K*(L+N) ≐ T*V) ⋏
      (H ≐ (L+N)+monus H (L+N))) := by
  intro K S V L N
  have hFact := Primes.fact_pos (Γ := Γ) C
  have hS : Γ ⊢[PRAAx] S ≐ succ (pred S) := by
    ipra_pos with [hFact, hW] using [S, fineStart]
  have hDiv : Γ ⊢[PRAAx] dvd K S := dvd_mul W (Primes.dvd_fact hk)
  have exactStart : Γ ⊢[PRAAx] K*L ≐ S := (eq_of_dvd hDiv).eqSymm
  have hK := dvd_le hDiv hS
  have hL : Γ ⊢[PRAAx] le one L :=
    Division.le_quo_of_mul_le (.eqRefl K) (by ipra_le! with [hK])
  have hWidth : Γ ⊢[PRAAx] lt one (E*T) := by ipra_le! with [hE, hT]
  have positiveWidth := Common.one_le_monus_of_lt one (E*T) hWidth
  have hN : Γ ⊢[PRAAx] le one N := by
    ipra_pos with [positiveWidth, hL] using [N, columnLength, L]
  have exactLength : Γ ⊢[PRAAx] K*N ≐ monus (E*T) one*S := by
    have unfactored : Γ ⊢[PRAAx] K*N ≐ monus (E*T) one*(K*L) := by
      dsimp only [N, columnLength, L]
      ipra_ring
    exact unfactored.eqTrans (congrMul (.eqRefl _) exactStart)
  have width := eq_add_of_le (le_of_lt hWidth)
  have exactEnd : Γ ⊢[PRAAx] K*(L+N) ≐ T*V := by
    have distribute : Γ ⊢[PRAAx] K*(L+N) ≐ (one+monus (E*T) one)*S :=
      (mul_add K L N).eqTrans ((congrAdd exactStart exactLength).eqTrans (by ipra_ring))
    exact distribute.eqTrans ((congrMul width.eqSymm (.eqRefl S)).eqTrans (by dsimp only [V]; ipra_ring))
  have columnEnd : Γ ⊢[PRAAx] le (L+N) H := by ipra_le! with [exactEnd, hH] using [K, V, S]
  ipra_split!
  · exact hL
  · exact hN
  · exact exactStart
  · exact exactLength
  · exact exactEnd
  · exact eq_add_of_le columnEnd

#print axioms common_interval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonInterval
