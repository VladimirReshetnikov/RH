import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRefinedGridQuadrature
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayOrder
import IPRADerivations.Core.BinderTactics

/-! Flatten the actual positive scalar theta majorant at the detector
mesh addresses. Unlike the complex Mellin fold, this scalar fold can
be restricted to the subinterval covered by reciprocal cells. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorFlatNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed subst_embed embed_multiply)
open RationalGaussianRealPart (embedBody embed_congr embed_sum)
open TwistThetaDetectorGrid (panelCount)
open GaussianWeightedNormRoots (lower subst_lower)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaRefinedGridQuadrature (refinedGrid refinedGridBody refined_grid_term)
open TwistThetaRefinedPanelQuadrature (fineValue refinementData fineBody fine_value_at refinedPanel
  subst_refinementData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatData (N prime K T R j p x z H : PTm n) : PTm n :=
  pairT (fraction one ((T*K)*R)) (refinementData N prime K (T*K) R j p x z H)

def flatBody (f : PTm 2) : PTm 2 := multiplyBody (embedBody (fineBody f))

ipra_subst flatData [subst_refinementData, subst_fraction]

private theorem sample_reindex (f : PTm 2) (i N prime K T panel R j p x z H : PTm n) :
    Γ ⊢[PRAAx] fineValue f (R*panel+i) N prime K (T*K) R j p x z H ≐
      fineValue f i N prime (K+panel) (T*K) R j p x z H := by
  let a := K*R+(R*panel+i)
  let b := (K+panel)*R+i
  let V := (T*K)*R
  have time : Γ ⊢[PRAAx] a ≐ b := by dsimp only [a, b]; ipra_ring
  change Γ ⊢[PRAAx] lower (thetaSum f N (succ prime) a V j p x z) V a H ≐
    lower (thetaSum f N (succ prime) b V j p x z) V b H
  ipra_congr (lower (thetaSum f (var 0) (succ (var 1)) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
    (var 3) (var 2) (var 8) : PTm 9) with
    [.eqRefl N, .eqRefl prime, time, .eqRefl V, .eqRefl j, .eqRefl p, .eqRefl x, .eqRefl z, .eqRefl H]
    using [subst_thetaSum, subst_lower, PTm.subst_succ]

private theorem flat_cell_at (f : PTm 2) (i N prime K U V R j p x z H : PTm n) :
    Γ ⊢[PRAAx] inst2 (flatBody f) i (pairT K (refinementData N prime U V R j p x z H)) ≐
      qmul K (embed (fineValue f i N prime U V R j p x z H)) := by
  refine (multiply_body_at (embedBody (fineBody f)) K i _).eqTrans (qmul_congr (.eqRefl K) ?_)
  simpa only [embedBody, RationalFiniteSum.term, inst2, subst_embed] using
    (embed_congr (fine_value_at (Γ := Γ) f i N prime U V R j p x z H))

private theorem flat_block_at (f : PTm 2) (N prime K T panel R j p x z H : PTm n)
    (hM : Γ ⊢[PRAAx] le one ((T*K)*R)) :
    Γ ⊢[PRAAx] inst2 (blockBody (flatBody f)) panel (pairT R (flatData N prime K T R j p x z H)) ≐
      embed (refinedPanel f N prime (K+panel) (T*K) R j p x z H) := by
  let d := flatData N prime K T R j p x z H
  let q := refinementData N prime (K+panel) (T*K) R j p x z H
  let w := fraction one ((T*K)*R)
  have inner : Γ ⊢[PRAAx] sum (offB (flatBody f)) R (pairT (R*panel) d) ≐
      sum (flatBody f) R (pairT w q) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hi] using [d, q, w, subst_flatData, subst_refinementData, subst_fraction]
    let sh (v : PTm n) := Syn.shift v
    let Δ := lt (var 0) (sh R) :: Γ.map Fm.shift
    let v := sh T*sh K
    let step := fraction one (v*sh R)
    let u := sh K+sh panel
    let d' := flatData (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    have left := inst2_offB_pair (Γ := Δ) (flatBody f) (var 0) (sh R*sh panel) d'
    have first := flat_cell_at (Γ := Δ) f (sh R*sh panel+var 0) (sh N) (sh prime) step (sh K) v
      (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    have shift := sample_reindex (Γ := Δ) f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh panel)
      (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    have last := flat_cell_at (Γ := Δ) f (var 0) (sh N) (sh prime) step u v
      (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    exact left.eqTrans (first.eqTrans ((qmul_congr (.eqRefl _) (embed_congr shift)).eqTrans last.eqSymm))
  have scaled := sum_multiply (Γ := Γ) (embedBody (fineBody f)) w R q
  have axis := qmul_congr (fraction_embedding one ((T*K)*R) hM).eqSymm (embed_sum (fineBody f) R q).eqSymm
  exact (block_body_at (flatBody f) R panel d).eqTrans
    (inner.eqTrans (scaled.eqTrans (axis.eqTrans (embed_multiply _ _).eqSymm)))

/-- The sum of the actual flat detector samples equals the original
panel-indexed quadrature with the same coefficient and root clocks. -/
theorem flat_integral_readback (f : PTm 2) (N prime K T R j p x z H : PTm n)
    (hM : Γ ⊢[PRAAx] le one ((T*K)*R)) :
    Γ ⊢[PRAAx] sum (flatBody f) (R*panelCount K T) (flatData N prime K T R j p x z H) ≐
      embed (refinedGrid f N prime K T R j p x z H) := by
  let d := flatData N prime K T R j p x z H
  let x' := refinementData N prime K T R j p x z H
  let P := panelCount K T
  refine (sum_blocks (flatBody f) R P d).eqTrans (?_ : Γ ⊢[PRAAx]
    sum (blockBody (flatBody f)) P (pairT R d) ≐ embed (refinedGrid f N prime K T R j p x z H))
  refine Prf.eqTrans ?_ (embed_sum (refinedGridBody f) P x').eqSymm
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] with [hM] using [d, x', subst_flatData, subst_refinementData]
  let sh (v : PTm n) := Syn.shift v
  have lhs := flat_block_at f (sh N) (sh prime) (sh K) (sh T) (var 0) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H) hM
  have rhs := embed_congr (refined_grid_term (Γ := lt (var 0) (sh P) :: Γ.map Fm.shift) f
    (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H))
  exact lhs.eqTrans (by simpa only [embedBody, RationalFiniteSum.term, inst2, subst_embed, sh, Syn.shift] using rhs.eqSymm)

#print axioms flat_integral_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorFlatNorm
