import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightColumnWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonInterval
import IPRADerivations.Core.RewriteTactics

/-! The exact common compact interval in a full native column, with an explicit tail radius. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonWindow

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open TwistThetaRightColumnTail (tail)
open TwistThetaRightColumnWindow (column_window)
open TwistThetaRightCommonInterval (fineStart columnStart columnLength common_interval)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightTimeKernel (quadrature)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The head costs `1/(E*(k+1))²` and the tail costs `1/(T*(k+1)²)`. -/
theorem native_common_window (C W E T H k j p z r w B : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hB : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] le j one)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    let K := succ k
    let V := E*fineStart C W
    let x := gridData r w B V
    Γ ⊢[PRAAx] distanceBounded (quadrature gridPhase H k V j p z x)
      (tail gridPhase (columnStart C W k) (columnLength C W E T k) k V j p z x)
      (E*E+T) (T*(K*K)*(E*E)) := by
  intro K V x
  let S := fineStart C W
  let L := columnStart C W k
  let N := columnLength C W E T k
  let M := monus H (L+N)
  let D := pw K (num 3)*(L+N)
  ipra_rcases (common_interval C W E T H k hk hW hE hT hH) as
    ⟨hL, _, start, _, finish, lengthEq⟩
  have hS : Γ ⊢[PRAAx] le one S := by
    ipra_pos with [Primes.fact_pos (Γ := Γ) C, hW] using [S, fineStart]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hS, hE] using [V]
  have hD : Γ ⊢[PRAAx] le one (D*(V*V)) := by
    ipra_pos with [hV, hL] using [D, K]
  have hDen : Γ ⊢[PRAAx] le one (T*(K*K)*(E*E)) := by
    ipra_pos with [hT, hE] using [K]
  have read : Γ ⊢[PRAAx] quadrature gridPhase ((L+N)+M) k V j p z x ≐
      quadrature gridPhase H k V j p z x := by
    ipra_congr (quadrature gridPhase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
      with [lengthEq.eqSymm, Prf.eqRefl k, Prf.eqRefl V, Prf.eqRefl j, Prf.eqRefl p, Prf.eqRefl z, Prf.eqRefl x]
      using [quadrature, TwistThetaRightTimeKernel.subst_kernelData, GaussianRationalFiniteSum.subst_sum]
  have source := column_window L N M k V j p z r w B hL hB hV hj hw
  have compact : Γ ⊢[PRAAx] distanceBounded (quadrature gridPhase H k V j p z x)
      (tail gridPhase L N k V j p z x) (V*(V*V)+(L*L)*D) (D*(V*V)) := by
    ipra_dist_congr source with [read]
  have cube : Γ ⊢[PRAAx] D ≐ (K*K)*(K*(L+N)) := by
    dsimp only [D]
    ipra_pow_eq
  change Γ ⊢[PRAAx] K*L ≐ S at start
  change Γ ⊢[PRAAx] K*(L+N) ≐ T*V at finish
  have later : Γ ⊢[PRAAx] D ≐ T*(K*K)*V :=
    cube.eqTrans ((congrMul (.eqRefl (K*K)) finish).eqTrans (by ipra_ring))
  have gridScale : Γ ⊢[PRAAx] V ≐ E*(K*L) := congrMul (.eqRefl E) start.eqSymm
  have radius : Γ ⊢[PRAAx] (V*(V*V)+(L*L)*D)*(T*(K*K)*(E*E)) ≐ (E*E+T)*(D*(V*V)) := by
    ipra_rw [later, gridScale]
    ipra_ring
  exact distance_radius_mono _ _ _ _ _ _ hD hDen
    (le_congr radius.eqSymm (.eqRefl _) (le_refl _)) compact

#print axioms native_common_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonWindow
