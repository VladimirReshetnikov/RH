import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsRational

/-! Simultaneous local and archimedean estimates for the same
rational determinant. Only its logarithmic bound is scaled by the
replication count. The principal tests stay at the original degree. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open RationalMonicSplitPlaceComparison (diagonal nonzeroEntries)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateCeiling (under)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

theorem principal_of_factor_prices (z : SourceData) (u R b : ZB)
    (A h r q m N U V y D : PTm 1) (arch : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (rows : Γ ⊢[PRAAx] principalRows z u R A h r q m N)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m)
    (pay : Γ ⊢[PRAAx] zle (b.sum m y) (ZT.ofNat h*arch)) :
    let Q := determinant (diagonal q m) m
    let X := zabs (numeratorOf Q)
    let Y := denominatorOf Q
    Γ ⊢[PRAAx] nonzero Q ⋏ principalPlaces z R A h r Q N ⋏
      bounded (embed Q) X Y ⋏ under X Y D (ZT.ofNat h*arch) := by
  intro Q X Y
  have e := absolute_of_factor_prices b q U V y m D hd hs caps rates
  exact .andI e.andE₁ (.andI (principal_places_of_rows _ _ _ _ _ _ _ _ _ hs rows)
    (.andI e.andE₂.andE₁ (TerminalLiftKernel.Program.spend hd e.andE₂.andE₂ pay)))

theorem replicated_log_of_cap (q U V D J P h : PTm 1) (arch : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] nonzero q)
    (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D (ZT.ofNat h*arch)) :
    Γ ⊢[PRAAx] logBound q (J*P) D (ZT.ofNat (J*P*h)*arch) := by
  have e := log_of_cap q (J*P) U V D _ hd hq cap rate
  refine TerminalLiftKernel.Program.spend hd e ?_
  ipra_zle 0

theorem estimates_of_principal_factors (z : SourceData) (u R b : ZB)
    (A h r q m N U V y D J : PTm 1) (arch : ZT 1)
    (hz : Γ ⊢[PRAAx] le one z.baseLogDen) (hd : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (rows : Γ ⊢[PRAAx] principalRows z u R A h r q m N)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m)
    (pay : Γ ⊢[PRAAx] zle (b.sum m y) (ZT.ofNat h*arch)) :
    let Q := determinant (diagonal q m) m
    let P := clearing z A
    Γ ⊢[PRAAx] nonzero Q ⋏ TerminalCorrectedGain.tests (copiesAt z r) (correction z A r R)
      P Q P h N N (var 0) ⋏ logBound Q (J*P) D (ZT.ofNat (J*P*h)*arch) := by
  intro Q P
  have e := principal_of_factor_prices z u R b A h r q m N U V y D arch hd hs rows caps rates pay
  ipra_rcases e as ⟨nz,places,cap,rate⟩
  exact .andI nz (.andI (finite_of_principal _ _ _ _ _ _ _ hz places)
    (replicated_log_of_cap _ _ _ _ _ _ _ _ hd nz cap rate))

#print axioms principal_of_factor_prices
#print axioms replicated_log_of_cap
#print axioms estimates_of_principal_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
