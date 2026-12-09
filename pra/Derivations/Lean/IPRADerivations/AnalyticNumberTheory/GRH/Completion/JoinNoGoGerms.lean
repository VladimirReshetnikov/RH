import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoRoom

/-!
# The stage-zero no-go from the germ hypothesis of the joined continuation

`JoinNoGoRoom.join_no_go` takes the stage-zero germ data at the demand `p₀ = firstDemand` (the
canonical coefficients and the cap `|C₀| ≤ c(x)` on `|z| ≤ 32`). In
`OneBlockJoin.one_block_contradiction` they are part of `germs` (the wide germ inputs on the
schedule) at the stage `t = 0`, read at the demand `D(0, k₁)`, `k₁ = horizon D T P 1 x`; the two
demands agree when `0 < T(x)` (`BackwardDemand.horizon_step`).

* `subst_wideGerm`: substitution through `WideCapAssembly.wideGermInputs`;
* `stage_zero_germ`: from `germs` and `0 < T(x)`, the canonical coefficients and the cap of `C₀`
  at `firstDemand`;
* `join_no_go_of_germs`: `join_no_go` with the hypotheses `hcan₀`, `cap₀` replaced by `germs`.
  Every hypothesis of `join_no_go_of_germs` except `kfloor`, `hT`, `huv`, `hk` is a hypothesis of
  `one_block_contradiction` (verbatim).

Not proved here: the kernel floor `kfloor`; `hT : 0 < T(x)`, `huv : u ≤ v` and
`hk : k + 3 ≤ F(x)` are explicit hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoGerms

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open WideCapAssembly (wideGermInputs)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ChartRecentringGuard (constantCap capAt constant_cap_at)
open ContinuationAssembly (saturatedGrid contDemand nextDemand firstDemand)
open OneBlockRows (oneOrder)
open OneBlockJoin (joinBound joinInputs joinGrid joinStage joinWindowProgram joinWeight joinArgument joinWindow)
open JoinNoGoMass (kernelFloor)
open JoinNoGoCap (massWindow)
open JoinNoGoRoom (join_no_go)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_wideGerm {m : ℕ} (σ : Fin n → PTm m) (G : PTm 3) (cap : PTm 2) (D : PR 3) (t k x : PTm n) :
    (wideGermInputs G cap D t k x).subst σ =
      wideGermInputs G cap D (Syn.subst σ t) (Syn.subst σ k) (Syn.subst σ x) := by
  simp [wideGermInputs, FinitePolePilotChain.subst_diskCap,
    PrimeRemainderLaplaceCauchyDiskCaps.subst_canonicalCoefficients, FinitePolePilotTransfer.subst_chartOverlap,
    LeanProofs.IPRA.Foundations.SequenceComposition.subst_length]

/-- **The stage-zero germ** at `firstDemand`, from `germs` and `0 < T(x)`. -/
theorem stage_zero_germ (g : Grid) (c T P : PTm 1) (G : PTm 3) (x : PTm n)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x))) :
    Γ ⊢[PRAAx] canonicalCoefficients (inst3 G zero (firstDemand g c T P x) x)
        (inst3 degreeProgram zero (firstDemand g c T P x) x) (succ (inst3 degreeProgram zero (firstDemand g c T P x) x)) ⋏
      diskCap (inst3 G zero (firstDemand g c T P x) x) (num 32) one (capAt c x) one := by
  let D := contDemand g c
  let k₁ := horizon D (scalarAt T x) (scalarAt P x) (succ zero) x
  have g0 : Γ ⊢[PRAAx] wideGermInputs G (constantCap c) D zero k₁ x := by
    have h : Γ ⊢[PRAAx] lt zero (scalarAt T x) ⟶ wideGermInputs G (constantCap c) D zero k₁ x := by
      simpa [onSchedule, subst_wideGerm] using germs.allE zero
    exact h.impE hT
  have hstep : Γ ⊢[PRAAx] ap3 D zero k₁ x ≐ firstDemand g c T P x := (horizon_step D _ _ zero x hT).eqSymm
  have both : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G zero (ap3 D zero k₁ x) x)
        (inst3 degreeProgram zero (ap3 D zero k₁ x) x) (succ (inst3 degreeProgram zero (ap3 D zero k₁ x) x)) ⋏
      diskCap (inst3 G zero (ap3 D zero k₁ x) x) (num 32) one (capAt c x) one := by
    have cap := g0.andE₂.andE₂.andE₁
    rw [constant_cap_at] at cap
    exact .andI g0.andE₂.andE₁ cap
  ipra_eqSubst (canonicalCoefficients (inst3 G zero (var 0) (Syn.shift x))
      (inst3 degreeProgram zero (var 0) (Syn.shift x)) (succ (inst3 degreeProgram zero (var 0) (Syn.shift x))) ⋏
    diskCap (inst3 G zero (var 0) (Syn.shift x)) (num 32) one (capAt c (Syn.shift x)) one : Fm PTm (n+1))
    using hstep, both [PrimeRemainderLaplaceCauchyDiskCaps.subst_canonicalCoefficients,
      FinitePolePilotChain.subst_diskCap, ChartRecentringGuard.subst_capAt]

/-- **The stage-zero no-go from the hypotheses of `one_block_contradiction`**: (i), `germs`, `hC₀`,
`initial`, `hu`, `hv` (verbatim), with the kernel floor `κ_i ≥ 2^(-k)` on the first `2 · 2^(c+r)`
nodes of the anchored stage zero, `0 < T(x)`, `u ≤ v` and `k + 3 ≤ F(x)`, derive every formula. -/
theorem join_no_go_of_germs (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G : PTm 3) (x k : PTm n) (φ : Fm PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P) (le one M) (joinWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs g s₀ c T P)) (lift (oneOrder (saturatedGrid g T) (joinBound g c T P))) M)
      (joinWindow g s₀ c T P x) x)
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (joinWeight g s₀ c T P) (joinArgument g s₀ c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (joinWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (kfloor : Γ ⊢[PRAAx] kernelFloor (joinStage g s₀ c T P) (massWindow g s₀ c T P x) (pairT zero x) (pw two k))
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (huv : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x))
    (hk : Γ ⊢[PRAAx] le (k+num 3) (scalarAt (joinBound g c T P) x)) :
    Γ ⊢[PRAAx] φ := by
  have germ0 := stage_zero_germ g c T P G x hT germs
  exact join_no_go g s₀ M c T P G x k φ srcF srcG unitAtNodes scalar hu hv hT hC₀ germ0.andE₁ germ0.andE₂ initial
    kfloor huv hk

#print axioms stage_zero_germ
#print axioms join_no_go_of_germs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoGerms
