import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryNormEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactors

/-! It suffices to find an original norm with a rational cap, a principal estimate at each prime and one joint price bound. The replicated rank and the rounded unit corrections are determined internally. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend)
open TerminalDeterminantProduct (clearing correction principalPlaces finite_of_principal
  principalNet principalResidual net_of_principal logBound log_of_cap)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction)
open TerminalSourceCredit (count)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator exact_scale)

variable {Γ : List (Fm PTm 1)}

variable (a : Request) (t B : PTm 1)

def principalData := data a.movingInputs cutoffCoordinate (movingOrder t) B
  (fieldPrime a.movingInputs (movingOrder t))

def principalEstimates (R : ZB) (q A h r v U V : PTm 1) (arch : ZT 1) :=
  let s := a.movingInputs
  let T := movingOrder t
  let z := principalData a t B
  let extra := succ (denominatorOf q)
  nonzero q ⋏ rankFraction s cutoffCoordinate T r v ⋏
    principalPlaces z R A h r q (count z+extra) ⋏ bounded (embed q) U V ⋏
    under U V (denominator s cutoffCoordinate T B) (ZT.ofNat h*arch) ⋏
    principalNet s T B (fieldDiscriminant s) A h r R extra v arch

theorem estimates_of_principal (R : ZB) (q A h r v U V : PTm 1) (arch : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) a.N) :
    let s := a.movingInputs
    let T := movingOrder t
    let z := principalData a t B
    let P := clearing z A
    let J := repetitions a t B
    let W := principalResidual s T B (fieldDiscriminant s) A h r R (succ (denominatorOf q))
    [principalEstimates a t B R q A h r v U V arch,le one B,a.supplyGuard t] ⊢[PRAAx]
      normEstimates a t B (correction z A r R) q P h r (ZT.ofNat (J*P*h)*arch) (ZT.ofNat (J*h)*W) := by
  intro s T z P J W
  let Δ := [principalEstimates a t B R q A h r v U V arch,le one B,a.supplyGuard t]
  have input : Δ ⊢[PRAAx] principalEstimates a t B R q A h r v U V arch := Prf.hyp0
  dsimp only [principalEstimates] at input
  ipra_rcases input as ⟨nz,fit,loc,cap,rate,net⟩
  have src := a.supply_sources t
  have places := a.supply_large t
  have far := (prime_of_supply a t B hN).andE₂.andE₂.andE₂.andE₁
  have pos : Δ ⊢[PRAAx] le one B := Prf.hyp1
  have hd := (exact_scale s cutoffCoordinate T B src.andE₁.wk.wk src.andE₂.wk.wk places.wk.wk pos).andE₁
  have log := log_of_cap q (J*P) U V _ (ZT.ofNat h*arch) hd nz cap rate
  have pow : Δ ⊢[PRAAx] logBound q (J*P) (denominator s cutoffCoordinate T B)
      (ZT.ofNat (J*P*h)*arch) := by
    refine TerminalLiftKernel.Program.spend hd log ?_
    exact PolynomialBisection.zle_congr rfl
      (by simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,_root_.mul_assoc])
      (PolynomialBisection.zle_refl _)
  exact .andI nz (.andI (finite_of_principal z R A h r q _ (GammaEulerMesh.factorial_positive _) loc)
    (.andI pow (net_of_principal s T B (fieldDiscriminant s) A h r R (succ (denominatorOf q))
      v arch src.wk.wk places.wk.wk pos far.wk.wk fit net)))

def principalNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard a.tailOrder) ![x] →
    ∃ (B : PTm 1) (R : ZB) (q A h r v U V : PTm 1) (arch : ZT 1),
      le one B ∈ theory M x ∧
      le one (clearing (principalData a a.tailOrder B) A*h*r) ∈ theory M x ∧
      principalEstimates a a.tailOrder B R q A h r v U V arch ∈ theory M x

theorem combined_of_principal (y : PTm 1) (h : principalNorms y) : combinedNorms y := by
  intro M x gen dom guard
  let a := (ordinary y).actual cutoff y
  obtain ⟨B,R,q,A,d,r,v,U,V,arch,pos,rep,est⟩ := h M x gen dom guard
  have use := prepend est (prepend pos (prepend (dom.ordinary_supply y)
    (by simp [Uses] : Uses (theory M x) [])))
  have pay := estimates_of_principal a a.tailOrder B R q A d r v U V arch (le_add_left _ _)
  exact ⟨B,_,q,_,d,r,_,_,pos,rep,close (maximal M x) use pay⟩

theorem rh_of_principal_norms_at_cutoff (h : principalNorms cutoff) : RHDerivable :=
  rh_of_combined_norms_at_cutoff (combined_of_principal _ h)

theorem rh_of_principal_norms (first : principalNorms cutoff) (_second : principalNorms (two*cutoff)) :
    RHDerivable := rh_of_principal_norms_at_cutoff first

#print axioms estimates_of_principal
#print axioms combined_of_principal
#print axioms rh_of_principal_norms_at_cutoff
#print axioms rh_of_principal_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
