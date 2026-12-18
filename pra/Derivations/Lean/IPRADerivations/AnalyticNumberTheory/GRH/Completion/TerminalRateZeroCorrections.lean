import IPRADerivations.Foundations.SignedCeilings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountGeometry

/-! # The account with no additional scalar correction at finite places

When the two rational multipliers have already cleared all local
columns, both extra rows can be zero. The determinant and its support
still determine the mesh. The separate index charge is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_exact)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open TerminalEmbeddingSource (fees)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch fee)
open TerminalRateVolumeCancellation (joint combined)

variable {Γ : List (Fm PTm 1)}

theorem fee_zero (z : Chart) (s : SourceData) (D M L : PTm 1) (hz : Γ ⊢[PRAAx] le one z.clearing) :
    Γ ⊢[PRAAx] ZT.eq (fee z s D M L (ZB.ofNat zero)) (ZT.ofNat zero) := by
  let t := (weighted (fees (ZB.ofNat zero) one z.degree) (column M L)).sum (z.extent s) (var 0)
  let d := z.clearing * fact L
  have hd := Common.one_le_mul _ _ hz (factorial_positive (Γ := Γ) L)
  have eq : Γ ⊢[PRAAx] ZT.eq t (ZT.ofNat zero) :=
    (add_zero t.pos).eqTrans (zero_add t.pos).eqSymm
  change Γ ⊢[PRAAx] ZT.eq (zceil (ZT.ofNat D*t) d) (ZT.ofNat zero)
  refine zceil_exact hd ?_
  ipra_lc 𝔞 D*ZT.toZ_eq eq

private theorem joint_zero (a : Arch) (z : Chart) (o : SourceData) (D M L : PTm 1)
    {S E F : PTm 1} {cov : ZT 1} {debit volume aux : PTm 1}
    (hz : Γ ⊢[PRAAx] le one z.clearing)
    (hg : z.gamma = ZB.ofNat zero) (hv : z.volume = ZB.ofNat zero)
    (price : Γ ⊢[PRAAx] joint (initial a) z.auxiliary S E F cov debit volume aux) :
    Γ ⊢[PRAAx] joint (TerminalRateExactFees.budget a z o D M L) z.auxiliary S E F cov debit volume aux := by
  have free := fee_zero z o D M L hz
  dsimp only [joint,combined,TerminalRateExactFees.budget,initial] at price ⊢
  rw [hg,hv]
  ipra_zle zsl price with -𝔞 (S*E*F*succ z.auxiliary)*ZT.toZ_eq free

theorem geometry_of_zero (s : Inputs) (t B D r v : PTm 1) (z : Chart) (a : Arch)
    (hz : Γ ⊢[PRAAx] le one z.clearing)
    (hg : z.gamma = ZB.ofNat zero) (hv : z.volume = ZB.ofNat zero)
    (price : Γ ⊢[PRAAx] geometryUsing s t B D r v z (initial a)) :
    Γ ⊢[PRAAx] geometry s t B D r v z a := by
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  exact joint_zero a z o (denominator s x t B) c.mesh c.horizon hz hg hv price

#print axioms fee_zero
#print axioms geometry_of_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
