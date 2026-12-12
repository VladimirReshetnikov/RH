import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFrameSignedTrace
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayOrder
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The original frame coordinate divides the exact signed trace
numerator by the conductor and reverses its sign. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFrameCoordinateDenominator

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalArithmetic (add multiply negative represents subst_represents)
open RationalGaussianEmbedding (embed embed_add embed_multiply embed_negative subst_embed)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_negative represents_multiply)
open RationalSignedCommonDenominator (add_same represented_normalize)
open TerminalVacuumFrameSignedTrace (traceNumerator rational_at rationalWeight trace_normalize)
open TerminalVacuumZetaCoordinate (arithmetic coordinate exactBody numerator subst_arithmetic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem trace_weight (P k i : PTm n) :
    Γ ⊢[PRAAx] embed (rationalWeight P k i) ≐ arithmetic P k i := by
  let e := TerminalVacuumZetaCoordinate.exponent P k i
  let U := TerminalVacuumRamanujanTrace.part true P e
  let V := TerminalVacuumRamanujanTrace.part false P e
  let u := fraction U one
  let v := fraction V one
  have hu : Γ ⊢[PRAAx] represents u (ZT.ofNat U) one := normalize_preserves_value _ _ (le_refl one)
  have hv : Γ ⊢[PRAAx] represents v (ZT.ofNat V) one := normalize_preserves_value _ _ (le_refl one)
  have sum := add_same u (negative v) one _ _ (le_refl one) hu (represents_negative v _ _ hv)
  have e₂ : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat U + -(ZT.ofNat V)) (TerminalVacuumFrameSignedTrace.integerWeight P k i) := by
    apply ZT.derive
    change ZT.toZ Γ (ZT.ofNat U + -(ZT.ofNat V)) = ZT.toZ Γ (⟨U,V⟩ : ZT n)
    rw [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat,ZT.toZ_ofNat]
    exact (sub_eq_add_neg _ _).symm
  have r := GaussianRationalHorner.scalar_congr (.eqRefl _) e₂ (.eqRefl _) sum
  have rr := represented_normalize _ one _ (le_refl one) (RationalArithmetic.add_guard u (negative v)) r
  have left := GaussianEulerDecayOrder.fraction_embedding (Γ := Γ) U one (le_refl one)
  have right := GaussianEulerDecayOrder.fraction_embedding (Γ := Γ) V one (le_refl one)
  exact (RationalGaussianEmbedding.embed_congr rr.eqSymm).eqTrans
    ((embed_add u (negative v)).eqTrans
      (qadd_congr left ((embed_negative v).eqTrans (MetricTactics.qnegative_congr right))))

private theorem embedded_body_at (f : PTm 2) (i x : PTm n) : inst2 (embedBody f) i x = embed (inst2 f i x) := by
  simp only [embedBody,subst_embed,inst2]

private theorem frame_term (f : PTm 2) (P k i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody f) i (TerminalVacuumZetaCoordinate.data P k x) ≐
      qmul (inst2 f i x) (arithmetic P k i) := by
  ipra_eval [exactBody,TerminalVacuumZetaCoordinate.data,subst_arithmetic]
  exact qmul_congr (congrInst2 f (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem numerator_read (f : PTm 2) (P k N x : PTm n) :
    Γ ⊢[PRAAx] numerator (embedBody f) P k N x ≐
      embed (RationalFiniteSum.sum (TerminalVacuumFrameSignedTrace.rationalBody f) N
        (TerminalVacuumFrameSignedTrace.data P k x)) := by
  let F := TerminalVacuumFrameSignedTrace.rationalBody f
  let y := TerminalVacuumFrameSignedTrace.data P k x
  have same : Γ ⊢[PRAAx] numerator (embedBody f) P k N x ≐
      GaussianRationalFiniteSum.sum (embedBody F) N y := by
    unfold numerator
    ipra_qsum_congr [_hi] using [y,TerminalVacuumFrameSignedTrace.subst_data,TerminalVacuumZetaCoordinate.subst_data]
    ipra_scope i sh Δ
    let P' := sh P
    let k' := sh k
    let x' := sh x
    have read := frame_term (Γ := Δ) (embedBody f) P' k' i x'
    have right := rational_at (Γ := Δ) f P' k' i x'
    rw [embedded_body_at] at read ⊢
    exact read.eqTrans ((qmul_congr (.eqRefl _) (trace_weight P' k' i).eqSymm).eqTrans
      ((embed_multiply _ _).eqSymm.eqTrans (RationalGaussianEmbedding.embed_congr right.eqSymm)))
  exact same.eqTrans (embed_sum F N y).eqSymm

private theorem negative_scale (P D : PTm n) (a : ZT n)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (qnegative (radiusPoint one P)) (embed (normalize a D)) ≐
      embed (normalize (-a) (D*P)) := by
  let v := fraction one P
  have den := Common.one_le_mul _ _ hD hP
  have base : Γ ⊢[PRAAx] represents v (ZT.ofNat one) P := normalize_preserves_value _ _ hP
  have neg := represents_negative v _ _ base
  have product := represents_multiply (negative v) (normalize a D) _ _ P D neg
    (normalize_preserves_value a D hD)
  have rep : Γ ⊢[PRAAx] represents (multiply (negative v) (normalize a D)) (-a) (D*P) := by
    ipra_lc [represents] ZT.toZ_eq product
  have normal := represented_normalize _ _ _ den (RationalArithmetic.multiply_guard _ _) rep
  have scalar := (GaussianEulerDecayOrder.fraction_embedding one P hP).eqTrans
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point one P hP)
  exact (qmul_congr (MetricTactics.qnegative_congr scalar).eqSymm (.eqRefl _)).eqTrans
    ((qmul_congr (embed_negative v).eqSymm (.eqRefl _)).eqTrans
      ((embed_multiply _ _).eqSymm.eqTrans (RationalGaussianEmbedding.embed_congr normal)))

/-- The exact frame coordinate comes from a signed integer over D·P.
The calculation uses the actual finite Ramanujan trace polynomial. -/
theorem coordinate_denominator (f : PTm 2) (b : ZB) (P k N x y D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 f (var 0) (Syn.shift x)) (b.val (var 0) (Syn.shift y)) (Syn.shift D))) :
    Γ ⊢[PRAAx] coordinate (embedBody f) P k N x ≐
      embed (normalize (-(traceNumerator b P k N y)) (D*P)) := by
  have trace := (numerator_read f P k N x).eqTrans
    (RationalGaussianEmbedding.embed_congr (trace_normalize f b P k N x y D hD rows))
  exact (qmul_congr (.eqRefl _) trace).eqTrans (negative_scale P D _ hP hD)

#print axioms numerator_read
#print axioms coordinate_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFrameCoordinateDenominator
