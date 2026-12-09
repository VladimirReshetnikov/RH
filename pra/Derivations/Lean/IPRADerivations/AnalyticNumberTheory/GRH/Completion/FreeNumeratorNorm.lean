import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapMass

/-!
# The logarithmic normalisation of the free-numerator stage zero

Notation of `DecayCapMass`, on the free grid of `FreeNumeratorGrid`: the anchored stage zero of
`G` at `y = (0, x)`, the density grid `gd = stageGrid (freeGrid G s₀ c T P)` with denominator
`b = 2^v`, the kernel grid `gk = freeStage G s₀ c T P` with denominator `b' = 2^(v+r)`, the anchor
exponent `r = freeAnchor`, the stored positive centre `c₊` of `gd`.

The normalisation program of `DecayCapMass` reads the anchor, the centre and the shift numerator
`u`, none of which depends on the kernel numerator; it is restated here for the free grid:

* `freeKDen` (`b'`), `freeNormDen` (`B = b 2^ν`), `freeBaseConst` (`Y = 2 + r + c₊`),
  `freeLogConst` (`32 Y 2^(64u)`), `freeLogExponent`, and the normalisation
  `freeLogNorm G s₀ c T P = r + binaryLength(32 Y 2^(64u))`;
* `free_log_norm_at`, `free_log_norm_pow`: its reading and `2^ν = 2^(r + Λ)`;
* `free_stage_ready`: `sourceReady gd y` from the source hypotheses (i) of the consumer
  (`OneBlockRows.one_block_inputs`, generic in the grid).

Not proved here (explicit hypotheses of `free_stage_ready`): `srcF`, `srcG`, `unitAtNodes`,
`scalar`, `hv`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength subst_binaryLength)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen sourceReady)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid source_ready_stage)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoin (joinBound)
open FreeNumeratorGrid (freeInputs freeGrid freeAnchor freeStage freeWindow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The kernel denominator `b' = 2^(v+r)` of the free stage zero. -/
def freeKDen (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  nodeDen (freeStage G s₀ c T P) (pairT zero x)
ipra_subst freeKDen [nodeDen, subst_scalarAt]

/-- The normalised denominator `B = b 2^ν`. -/
def freeNormDen (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  nodeDen (stageGrid (freeGrid G s₀ c T P)) (pairT zero x)*pw two (scalarAt ν (sndT (pairT zero x)))
ipra_subst freeNormDen [nodeDen, subst_scalarAt]

/-- The base constant `Y = 2 + r + c₊`. -/
def freeBaseConst (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  two+scalarAt (freeAnchor G s₀ c T P) x+scalarAt (stageGrid (freeGrid G s₀ c T P)).centerPos (pairT zero x)
ipra_subst freeBaseConst [subst_scalarAt]

/-- The constant `32 Y 2^(64u)` of the normalisation. -/
def freeLogConst (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  num 32*freeBaseConst G s₀ c T P x*pw two (num 64*scalarAt G.shiftNumerator x)
ipra_subst freeLogConst [subst_freeBaseConst, subst_scalarAt]

/-- The exponent `r + binaryLength(32 Y 2^(64u))`. -/
def freeLogExponent (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  scalarAt (freeAnchor G s₀ c T P) x+binaryLength (freeLogConst G s₀ c T P x)
ipra_subst freeLogExponent [subst_scalarAt, subst_binaryLength, subst_freeLogConst]

/-- **The logarithmic normalisation program** `ν = r + binaryLength(32 (2 + r + c₊) 2^(64u))`. -/
def freeLogNorm (G : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 := freeLogExponent G s₀ c T P (var 0)

theorem free_log_norm_at (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (freeLogNorm G s₀ c T P) x = freeLogExponent G s₀ c T P x := by
  show Syn.subst (fun _ => x) (freeLogExponent G s₀ c T P (var 0)) = _
  simp only [subst_freeLogExponent, Syn.subst_var]

/-- `2^ν = 2^(r + Λ)` at the stage datum for `ν = freeLogNorm`. -/
theorem free_log_norm_pow (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] pw two (scalarAt (freeLogNorm G s₀ c T P) (sndT (pairT zero x))) ≐
      pw two (scalarAt (freeAnchor G s₀ c T P) x+binaryLength (freeLogConst G s₀ c T P x)) := by
  have e : Γ ⊢[PRAAx] scalarAt (freeLogNorm G s₀ c T P) (sndT (pairT zero x)) ≐ scalarAt (freeLogNorm G s₀ c T P) x :=
    Prf.eqCongr (freeLogNorm G s₀ c T P) fun _ => snd_pair _ _
  rw [free_log_norm_at G s₀ c T P x] at e
  exact congrAp2 powF e (.eqRefl two)

/-- `sourceReady` of the density grid of the free stage zero from the source hypotheses (i). -/
theorem free_stage_ready (G : Grid) (s₀ : Inputs) (M c T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (freeGrid G s₀ c T P) (le one M) (freeWindow G s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (freeGrid G s₀ c T P)
      (scalarAtCutoff (liftInputs (freeInputs G s₀ c T P)) (lift (oneOrder G (joinBound G c T P))) M)
      (freeWindow G s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x)) :
    Γ ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero x) := by
  have inputs := one_block_inputs G (freeInputs G s₀ c T P) (joinBound G c T P) M x
    srcF srcG unitAtNodes scalar hv
  exact source_ready_stage (freeGrid G s₀ c T P) zero x inputs.andE₁

#print axioms free_log_norm_pow
#print axioms free_stage_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorNorm
