import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinGrid
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Core.BinderTactics

/-! Flatten the literal complex panel grid into a single consecutive
time mesh for the stored Mellin-polynomial table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinFlatGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianEulerIntegrandName (powerData powerF)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalBlockSums (block_body_at blockBody sum_blocks)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaLeftMellinFineCells (fineCell powerPrecision)
open TwistThetaLeftMellinGrid (gridIntegral gridBody gridData grid_panel_at subst_gridData)
open TwistThetaLeftMellinPanel (panelBody panelData panelIntegral panel_cell_at subst_panelData)
open TwistThetaOriginalTruncation (thetaSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatBody (f : PTm 2) : PTm 2 := multiplyBody (panelBody f)

def flatData (N prime K T R j p x z H w B : PTm n) : PTm n :=
  pairT (radiusPoint one ((T*K)*R)) (panelData N prime K (T*K) R j p x z H T w B)

ipra_subst flatData [subst_panelData, subst_radiusPoint]

def flatIntegral (f : PTm 2) (N prime K T R j p x z H w B : PTm n) : PTm n :=
  sum (flatBody f) (R*panelCount K T) (flatData N prime K T R j p x z H w B)

theorem flat_cell_at (f : PTm 2) (i N prime K T R j p x z H w B : PTm n) :
    Γ ⊢[PRAAx] inst2 (flatBody f) i (flatData N prime K T R j p x z H w B) ≐
      qmul (radiusPoint one ((T*K)*R)) (fineCell f i N prime K (T*K) R j p x z H T w B) :=
  (multiply_body_at (panelBody f) _ i _).eqTrans
    (qmul_congr (.eqRefl _) (panel_cell_at f i N prime K (T*K) R j p x z H T w B))

private theorem panel_cell_reindex (f : PTm 2) (i N prime K T panel R j p x z H w B : PTm n) :
    Γ ⊢[PRAAx] fineCell f (R*panel+i) N prime K (T*K) R j p x z H T w B ≐
      fineCell f i N prime (K+panel) (T*K) R j p x z H T w B := by
  let a := K*R+(R*panel+i)
  let a' := (K+panel)*R+i
  let b := (T*K)*R
  have time : Γ ⊢[PRAAx] a ≐ a' := by dsimp only [a, a']; ipra_ring
  have params : Γ ⊢[PRAAx] powerData w B a b ≐ powerData w B a' b := by
    ipra_congr (powerData (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl w, .eqRefl B, time, .eqRefl b]
  have pow : Γ ⊢[PRAAx] ap2 powerF (squarePrecision powerF (powerPrecision T H) (powerData w B a b)) (powerData w B a b) ≐
      ap2 powerF (squarePrecision powerF (powerPrecision T H) (powerData w B a' b)) (powerData w B a' b) := by
    ipra_congr (ap2 powerF (squarePrecision powerF (var 0) (var 1)) (var 1) : PTm 2)
      with [.eqRefl (powerPrecision T H), params]
  have theta : Γ ⊢[PRAAx] thetaSum f N (succ prime) a b j p x z ≐ thetaSum f N (succ prime) a' b j p x z := by
    ipra_congr (thetaSum f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl N, .eqRefl (succ prime), time, .eqRefl b, .eqRefl j, .eqRefl p, .eqRefl x, .eqRefl z]
  exact qmul_congr pow theta

private theorem flat_block_at (f : PTm 2) (N prime K T panel R j p x z H w B : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockBody (flatBody f)) panel (pairT R (flatData N prime K T R j p x z H w B)) ≐
      panelIntegral f N prime (K+panel) (T*K) R j p x z H T w B := by
  let d := flatData N prime K T R j p x z H w B
  let q := panelData N prime (K+panel) (T*K) R j p x z H T w B
  let step := radiusPoint one ((T*K)*R)
  have inner : Γ ⊢[PRAAx] sum (offB (flatBody f)) R (pairT (R*panel) d) ≐
      sum (multiplyBody (panelBody f)) R (pairT step q) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hi] using [d, q, step, subst_flatData, subst_panelData, subst_radiusPoint]
    let sh (a : PTm n) := Syn.shift a
    let Δ := lt (var 0) (sh R) :: Γ.map Fm.shift
    let t := flatData (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H) (sh w) (sh B)
    let s := radiusPoint one ((sh T*sh K)*sh R)
    let u := sh K+sh panel
    let v := sh T*sh K
    let q' := panelData (sh N) (sh prime) u v (sh R) (sh j) (sh p) (sh x) (sh z) (sh H) (sh T) (sh w) (sh B)
    have left := inst2_offB_pair (Γ := Δ) (flatBody f) (var 0) (sh R*sh panel) t
    have full := flat_cell_at (Γ := Δ) f (sh R*sh panel+var 0) (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j)
      (sh p) (sh x) (sh z) (sh H) (sh w) (sh B)
    have shift := panel_cell_reindex (Γ := Δ) f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh panel) (sh R) (sh j) (sh p)
      (sh x) (sh z) (sh H) (sh w) (sh B)
    have right := (multiply_body_at (Γ := Δ) (panelBody f) s (var 0) q').eqTrans
      (qmul_congr (.eqRefl s) (panel_cell_at f (var 0) (sh N) (sh prime) u v (sh R) (sh j)
        (sh p) (sh x) (sh z) (sh H) (sh T) (sh w) (sh B)))
    exact left.eqTrans (full.eqTrans ((qmul_congr (.eqRefl s) shift).eqTrans right.eqSymm))
  exact (block_body_at (flatBody f) R panel d).eqTrans
    (inner.eqTrans (sum_multiply (panelBody f) step R q))

/-- Flatten any initial segment of the complex detector panels at their
actual left endpoints, keeping the same finite scalar mesh. -/
theorem flat_prefix_readback (f : PTm 2) (P N prime K T R j p x z H w B : PTm n) :
    Γ ⊢[PRAAx] sum (flatBody f) (R*P) (flatData N prime K T R j p x z H w B) ≐
      sum (gridBody f) P (gridData N prime K T R j p x z H w B) := by
  let d := flatData N prime K T R j p x z H w B
  let t := gridData N prime K T R j p x z H w B
  refine (sum_blocks (flatBody f) R P d).eqTrans ?_
  change Γ ⊢[PRAAx] sum (blockBody (flatBody f)) P (pairT R d) ≐ sum (gridBody f) P t
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] using [d, t, subst_flatData, subst_gridData]
  let sh (a : PTm n) := Syn.shift a
  exact (flat_block_at f (sh N) (sh prime) (sh K) (sh T) (var 0) (sh R) (sh j) (sh p)
    (sh x) (sh z) (sh H) (sh w) (sh B)).eqTrans
    (grid_panel_at f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z)
      (sh H) (sh w) (sh B)).eqSymm

/-- The flat left-endpoint sequence has exactly the same complex sum as
the panel-indexed detector quadrature. -/
theorem flat_integral_readback (f : PTm 2) (N prime K T R j p x z H w B : PTm n) :
    Γ ⊢[PRAAx] flatIntegral f N prime K T R j p x z H w B ≐ gridIntegral f N prime K T R j p x z H w B :=
  flat_prefix_readback f (panelCount K T) N prime K T R j p x z H w B

#print axioms flat_prefix_readback
#print axioms flat_integral_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinFlatGrid
