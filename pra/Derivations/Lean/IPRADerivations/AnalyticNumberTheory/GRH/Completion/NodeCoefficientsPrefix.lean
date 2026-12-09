import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCoefficientsMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedWeightedMangoldtAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeCoefficientMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrierName
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-!
# The Mellin prime prefixes of two smoothing sources with the same twist and modulus

Notation of `PrimeRemainderMellinPrimeRows`: for a smoothing source `s` at an input `x` (mesh `M`,
horizon `H`, `F = H!`, cutoff `K`, twist `d`, modulus `q`) and a real point `y = a/b`,

    normalizedPrefix s a b k x = Σ_{j ≤ k} c_j (a − b j)₊ / (K! F a b),
    c_j = χ_q,d(j) · Λ_w(j; M, F) · ⌊K!/j⌋        (`arithmeticCoefficient`),

`Λ_w(p^e; M, F) = w(p; M, F)` the cleared harmonic weight of the prime base (`WeightedMangoldt.Lam`,
`RetainedWeightedMangoldtAgreement.weighted_mangoldt_at`), `χ` the twisted residue (`≤ 2`).
For `j ≤ K` the factor `⌊K!/j⌋/K!` is `1/j`, so `normalizedPrefix = (1/b) Σ_{j ≤ min(k, y)}
χ(j) (Λ_w(j)/F) (1/j) (1 − j/y)`.

## The comparison

Let `s₁` at `X` and `s₂` at `Y` have equal twist and modulus values, meshes `M, M' ≥ 1`,
horizons `H, H'`, cutoffs `K, K' ≥ k`. Row by row (`row_close`), `NodeCoefficientsMesh.weight_close`
at the prime base `p ≤ j ≤ k` and the identity `⌊K!/j⌋ K'! = ⌊K'!/j⌋ K!` give the cleared rows; summing
(`prefix_cleared`) and clearing the two panel masses (`cleared_distance`):

* `prefix_close`: `|normalizedPrefix s₁ a b k X − normalizedPrefix s₂ a b k Y| ≤ W/B` with

      W = 2·K'!·E·N,    B = M M' K! F K'! F' a b,
      E = meshError M M' F F' k,   N = hingeMass a b k K! = Σ_{j ≤ k} ⌊K!/j⌋ (a − b j)₊,

  that is (`E/(M M' F F') = 1/M + 1/M' + (Mk + M)/F + (M'k + M')/F'`,
  `N/(K! a b) = (1/b) Σ_{1 ≤ j ≤ min(k, y)} (1/j)(1 − j/y) ≤ H_k / b`):

      |Δ prefix| ≤ (2/b)·(Σ_{j ≤ y} (1/j)(1 − j/y))·(1/M + 1/M' + (k + 1)(M/F + M'/F')).

## Results (arbitrary terms, arbitrary context)

* `row_algebra`, `row_zero`, `close_of_zero`, `close_of_weight`, `cleared_distance`: algebra;
* `lam_close`: `M M'·|Λ_w(j; M, F) F' − Λ_w(j; M', F') F| ≤ E` for `j ≤ k`;
* `row_core`, `row_close`, `prefix_cleared`, `prefix_close` as above.

Not proved here: nothing beyond the displayed hypotheses. In particular nothing about which
meshes and horizons the sources carry (see `NodeCoefficientsNode`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt wt_at)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GeometricPrimeCoefficientMass (coefficient_at)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two)
open PrimeRemainderMellinPrimeRows (normalizedPrefix)
open PrimeRemainderPositiveLaplaceBarrierName (same_denominator_distance)
open PrimeRemainderRationalCutoffMonotonicity (body numerator parameters body_at scaled_sum subst_parameters)
open RetainedPrimePowerCoefficients (base indicator indicator_support)
open RetainedWeightedMangoldtAgreement (weighted_mangoldt_at)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NodeCoefficientsRounding (weight)
open NodeCoefficientsMesh (meshError weight_close)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Definitions -/

/-- The hinge weight `(j, F) ↦ ⌊F/j⌋`. -/
def hingeWeight : PTm 2 := quo (var 1) (var 0)

theorem hinge_weight_at (j x : PTm n) : inst2 hingeWeight j x = quo x j := by
  simp [inst2, hingeWeight]

/-- The hinge mass `N = Σ_{j ≤ k} ⌊F/j⌋ (a − b j)₊`; with `F = K!`, `N/(F a b) = (1/b) Σ_{j ≤ y} (1/j)(1 − j/y)`. -/
def hingeMass (a b k F : PTm n) : PTm n := numerator hingeWeight (succ k) a b F

/-- The scale `M M' F' K'!` of the rows of `s₁`. -/
def leftScale (s₁ s₂ : SmoothingData) (X Y : PTm n) : PTm n :=
  scalarAt s₁.mesh X * scalarAt s₂.mesh Y * fact (scalarAt s₂.horizon Y) * fact (scalarAt s₂.cutoff Y)

/-- The scale `M M' F K!` of the rows of `s₂`. -/
def rightScale (s₁ s₂ : SmoothingData) (X Y : PTm n) : PTm n :=
  scalarAt s₁.mesh X * scalarAt s₂.mesh Y * fact (scalarAt s₁.horizon X) * fact (scalarAt s₁.cutoff X)

/-- The scale `2 K'! E` of the error rows. -/
def errorScale (s₁ s₂ : SmoothingData) (X Y k : PTm n) : PTm n :=
  two * fact (scalarAt s₂.cutoff Y) *
    meshError (scalarAt s₁.mesh X) (scalarAt s₂.mesh Y) (fact (scalarAt s₁.horizon X)) (fact (scalarAt s₂.horizon Y)) k

/-! ### Algebra -/

theorem row_algebra (r A A' Q Q' KF KF' h M M' F F' E : PTm n)
    (hr : Γ ⊢[PRAAx] le r two)
    (hw : Γ ⊢[PRAAx] le (M * M' * (A * F')) (M * M' * (A' * F) + E))
    (hw' : Γ ⊢[PRAAx] le (M * M' * (A' * F)) (M * M' * (A * F') + E))
    (hG : Γ ⊢[PRAAx] Q * KF' ≐ Q' * KF) :
    Γ ⊢[PRAAx] le (M * M' * F' * KF' * (r * A * Q * h)) (M * M' * F * KF * (r * A' * Q' * h) + two * KF' * E * (Q * h)) ⋏
      le (M * M' * F * KF * (r * A' * Q' * h)) (M * M' * F' * KF' * (r * A * Q * h) + two * KF' * E * (Q * h)) :=
  .andI
    (by ipra_le 𝔞 r * 𝔞 h * 𝔞 KF' * 𝔞 Q * sl hw + 𝔞 KF' * 𝔞 E * 𝔞 Q * 𝔞 h * sl hr with
      𝔞 M * 𝔞 M' * 𝔞 F * 𝔞 r * 𝔞 A' * 𝔞 h * natEq hG)
    (by ipra_le 𝔞 r * 𝔞 h * 𝔞 KF' * 𝔞 Q * sl hw' + 𝔞 KF' * 𝔞 E * 𝔞 Q * 𝔞 h * sl hr with
      𝔞 M * 𝔞 M' * 𝔞 F * 𝔞 r * 𝔞 A' * 𝔞 h * natEq hG)

theorem row_zero (cL cR cE r A A' Q Q' h : PTm n) (hA : Γ ⊢[PRAAx] A ≐ zero) (hA' : Γ ⊢[PRAAx] A' ≐ zero) :
    Γ ⊢[PRAAx] le (cL * (r * A * Q * h)) (cR * (r * A' * Q' * h) + cE * (Q * h)) ⋏
      le (cR * (r * A' * Q' * h)) (cL * (r * A * Q * h) + cE * (Q * h)) :=
  .andI (by ipra_le 𝔞 cR * 𝔞 r * 𝔞 A' * 𝔞 Q' * 𝔞 h + 𝔞 cE * 𝔞 Q * 𝔞 h with 𝔞 cL * 𝔞 r * 𝔞 Q * 𝔞 h * natEq hA)
    (by ipra_le 𝔞 cL * 𝔞 r * 𝔞 A * 𝔞 Q * 𝔞 h + 𝔞 cE * 𝔞 Q * 𝔞 h with 𝔞 cR * 𝔞 r * 𝔞 Q' * 𝔞 h * natEq hA')

theorem close_of_zero (A A' M M' F F' E : PTm n) (h : Γ ⊢[PRAAx] A ≐ zero) (h' : Γ ⊢[PRAAx] A' ≐ zero) :
    Γ ⊢[PRAAx] le (M * M' * (A * F')) (M * M' * (A' * F) + E) ⋏ le (M * M' * (A' * F)) (M * M' * (A * F') + E) :=
  .andI (by ipra_le 𝔞 M * 𝔞 M' * 𝔞 A' * 𝔞 F + 𝔞 E with 𝔞 M * 𝔞 M' * 𝔞 F' * natEq h)
    (by ipra_le 𝔞 M * 𝔞 M' * 𝔞 A * 𝔞 F' + 𝔞 E with 𝔞 M * 𝔞 M' * 𝔞 F * natEq h')

theorem close_of_weight (A A' w w' M M' F F' E : PTm n) (h : Γ ⊢[PRAAx] A ≐ w) (h' : Γ ⊢[PRAAx] A' ≐ w')
    (hw : Γ ⊢[PRAAx] le (M * M' * (w * F')) (M * M' * (w' * F) + E))
    (hw' : Γ ⊢[PRAAx] le (M * M' * (w' * F)) (M * M' * (w * F') + E)) :
    Γ ⊢[PRAAx] le (M * M' * (A * F')) (M * M' * (A' * F) + E) ⋏ le (M * M' * (A' * F)) (M * M' * (A * F') + E) :=
  .andI (by ipra_le sl hw with 𝔞 M * 𝔞 M' * 𝔞 F * natEq h' - 𝔞 M * 𝔞 M' * 𝔞 F' * natEq h)
    (by ipra_le sl hw' with 𝔞 M * 𝔞 M' * 𝔞 F' * natEq h - 𝔞 M * 𝔞 M' * 𝔞 F * natEq h')

theorem cancel_eq {c a b : PTm n} (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] c * a ≐ c * b) :
    Γ ⊢[PRAAx] a ≐ b :=
  le_antisymm (Common.mul_cancel_le hc (le_congr (.eqRefl _) h (le_refl _)))
    (Common.mul_cancel_le hc (le_congr (.eqRefl _) h.eqSymm (le_refl _)))

/-! ### The Mangoldt coefficient at one row -/

/-- **The Mangoldt coefficients of two sources at one row `j ≤ k`.** -/
theorem lam_close (M M' H H' j k : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M')
    (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (M * M' * (Lam wt j (pairT M (fact H)) * fact H'))
        (M * M' * (Lam wt j (pairT M' (fact H')) * fact H) + meshError M M' (fact H) (fact H') k) ⋏
      le (M * M' * (Lam wt j (pairT M' (fact H')) * fact H))
        (M * M' * (Lam wt j (pairT M (fact H)) * fact H') + meshError M M' (fact H) (fact H') k) := by
  have wm := weighted_mangoldt_at (Γ := Γ) wt j (pairT M (fact H))
  have wm' := weighted_mangoldt_at (Γ := Γ) wt j (pairT M' (fact H'))
  have cases : Γ ⊢[PRAAx] (indicator j ≐ zero) ⋎ (indicator j ≐ one) := by
    unfold indicator
    exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
  refine .orE cases ?_ ?_
  · exact close_of_zero _ _ _ _ _ _ _ (wm.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))
      (wm'.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  · have sup := indicator_support (Γ := (indicator j ≐ one) :: Γ) j Prf.hyp0
    have hp1 : (indicator j ≐ one) :: Γ ⊢[PRAAx] le one (base j) := le_trans Common.one_le_two sup.andE₁.andE₁
    have hpj : (indicator j ≐ one) :: Γ ⊢[PRAAx] le (base j) j :=
      le_congr (pw_one _) sup.andE₂.andE₂
        (PowerCleared.pw_le_exp (Common.pos_of_one_le hp1) sup.andE₂.andE₁)
    have w1 : (indicator j ≐ one) :: Γ ⊢[PRAAx] Lam wt j (pairT M (fact H)) ≐ weight M (fact H) (base j) :=
      wm.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans ((one_mul _).eqTrans (wt_at _ _ _)))
    have w2 : (indicator j ≐ one) :: Γ ⊢[PRAAx] Lam wt j (pairT M' (fact H')) ≐ weight M' (fact H') (base j) :=
      wm'.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans ((one_mul _).eqTrans (wt_at _ _ _)))
    have close := weight_close M M' H H' (base j) k hM.wk hM'.wk hp1 (le_trans hpj hj.wk)
    exact close_of_weight _ _ _ _ _ _ _ _ _ w1 w2 close.andE₁ close.andE₂

/-! ### One row -/

theorem row_pos (r M M' H H' K K' j k a b : PTm n) (hr : Γ ⊢[PRAAx] le r two)
    (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M')
    (hK : Γ ⊢[PRAAx] le k K) (hK' : Γ ⊢[PRAAx] le k K') (hj : Γ ⊢[PRAAx] le j k) (hj1 : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] le (M * M' * fact H' * fact K' * (r * Lam wt j (pairT M (fact H)) * quo (fact K) j * monus a (b * j)))
        (M * M' * fact H * fact K * (r * Lam wt j (pairT M' (fact H')) * quo (fact K') j * monus a (b * j)) +
          two * fact K' * meshError M M' (fact H) (fact H') k * (quo (fact K) j * monus a (b * j))) ⋏
      le (M * M' * fact H * fact K * (r * Lam wt j (pairT M' (fact H')) * quo (fact K') j * monus a (b * j)))
        (M * M' * fact H' * fact K' * (r * Lam wt j (pairT M (fact H)) * quo (fact K) j * monus a (b * j)) +
          two * fact K' * meshError M M' (fact H) (fact H') k * (quo (fact K) j * monus a (b * j))) := by
  have fq := GammaEulerMesh.factorial_quotient j K hj1 (le_trans hj hK)
  have fq' := GammaEulerMesh.factorial_quotient j K' hj1 (le_trans hj hK')
  have hG : Γ ⊢[PRAAx] quo (fact K) j * fact K' ≐ quo (fact K') j * fact K :=
    cancel_eq hj1 (by ipra_lc 𝔞 (fact K') * natEq fq - 𝔞 (fact K) * natEq fq')
  have lam := lam_close M M' H H' j k hM hM' hj
  exact row_algebra r _ _ (quo (fact K) j) (quo (fact K') j) (fact K) (fact K') (monus a (b * j)) M M'
    (fact H) (fact H') _ hr lam.andE₁ lam.andE₂ hG

/-- **One row of the two cleared prefixes**, with the twisted residue `r ≤ 2` of either source. -/
theorem row_core (r M M' H H' K K' j k a b : PTm n) (hr : Γ ⊢[PRAAx] le r two)
    (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M')
    (hK : Γ ⊢[PRAAx] le k K) (hK' : Γ ⊢[PRAAx] le k K') (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (M * M' * fact H' * fact K' * (r * Lam wt j (pairT M (fact H)) * quo (fact K) j * monus a (b * j)))
        (M * M' * fact H * fact K * (r * Lam wt j (pairT M' (fact H')) * quo (fact K') j * monus a (b * j)) +
          two * fact K' * meshError M M' (fact H) (fact H') k * (quo (fact K) j * monus a (b * j))) ⋏
      le (M * M' * fact H * fact K * (r * Lam wt j (pairT M' (fact H')) * quo (fact K') j * monus a (b * j)))
        (M * M' * fact H' * fact K' * (r * Lam wt j (pairT M (fact H)) * quo (fact K) j * monus a (b * j)) +
          two * fact K' * meshError M M' (fact H) (fact H') k * (quo (fact K) j * monus a (b * j))) := by
  refine .orE (zero_or_succ j) ?_ ?_
  · have lam0 (y : PTm n) : (j ≐ zero) :: Γ ⊢[PRAAx] Lam wt j y ≐ zero :=
      (congrAp2 (sumF _) (congrSucc Prf.hyp0) (congrPairT Prf.hyp0 (.eqRefl _))).eqTrans
        (FactorialLambda.lam_zero wt y)
    exact row_zero _ _ _ _ _ _ _ _ _ (lam0 _) (lam0 _)
  · exact row_pos r M M' H H' K K' j k a b hr.wk hM.wk hM'.wk hK.wk hK'.wk hj.wk
      (Common.one_le_of_pos Prf.hyp0)

/-- **One row of the two prefixes, read from the sources.** -/
theorem row_close (s₁ s₂ : SmoothingData) (X Y a b k j : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt s₁.twist X ≐ scalarAt s₂.twist Y)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.modulus X ≐ scalarAt s₂.modulus Y)
    (hM : Γ ⊢[PRAAx] le one (scalarAt s₁.mesh X)) (hM' : Γ ⊢[PRAAx] le one (scalarAt s₂.mesh Y))
    (hK : Γ ⊢[PRAAx] le k (scalarAt s₁.cutoff X)) (hK' : Γ ⊢[PRAAx] le k (scalarAt s₂.cutoff Y))
    (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (inst2 (body (arithmeticCoefficient s₁)) j (parameters (leftScale s₁ s₂ X Y) a b X))
        (inst2 (body (arithmeticCoefficient s₂)) j (parameters (rightScale s₁ s₂ X Y) a b Y) +
          inst2 (body hingeWeight) j (parameters (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X)))) ⋏
      le (inst2 (body (arithmeticCoefficient s₂)) j (parameters (rightScale s₁ s₂ X Y) a b Y))
        (inst2 (body (arithmeticCoefficient s₁)) j (parameters (leftScale s₁ s₂ X Y) a b X) +
          inst2 (body hingeWeight) j (parameters (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X)))) := by
  have eL := body_at (Γ := Γ) (arithmeticCoefficient s₁) j (leftScale s₁ s₂ X Y) a b X
  have eR := body_at (Γ := Γ) (arithmeticCoefficient s₂) j (rightScale s₁ s₂ X Y) a b Y
  have eE := body_at (Γ := Γ) hingeWeight j (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X))
  rw [coefficient_at] at eL eR
  rw [hinge_weight_at] at eE
  have residue : Γ ⊢[PRAAx] twistedResidue (scalarAt s₂.twist Y) (scalarAt s₂.modulus Y) j ≐
      twistedResidue (scalarAt s₁.twist X) (scalarAt s₁.modulus X) j := by
    ipra_congr (twistedResidue (var 0) (var 1) (var 2) : PTm 3) with [hd.eqSymm, hq.eqSymm, .eqRefl j]
      using [twistedResidue, subst_eqb, subst_inst2, subst_ap2, PTm.subst_add, PTm.subst_monus,
        PTm.subst_succ, PTm.subst_zero]
  have eR' := eR.eqTrans (congrMul (.eqRefl _) (congrMul (congrMul (congrMul residue (.eqRefl _)) (.eqRefl _))
    (.eqRefl _)))
  have core := row_core (twistedResidue (scalarAt s₁.twist X) (scalarAt s₁.modulus X) j)
    (scalarAt s₁.mesh X) (scalarAt s₂.mesh Y) (scalarAt s₁.horizon X) (scalarAt s₂.horizon Y)
    (scalarAt s₁.cutoff X) (scalarAt s₂.cutoff Y) j k a b (twisted_residue_le_two _ _ _) hM hM' hK hK' hj
  exact .andI (le_congr eL.eqSymm (congrAdd eR' eE).eqSymm core.andE₁)
    (le_congr eR'.eqSymm (congrAdd eL eE).eqSymm core.andE₂)

/-! ### The two prefixes -/

/-- **The cleared prefixes**: `M M' F' K'!·P₁ ≤ M M' F K!·P₂ + 2K'!E·N` and conversely. -/
theorem prefix_cleared (s₁ s₂ : SmoothingData) (X Y a b k : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt s₁.twist X ≐ scalarAt s₂.twist Y)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.modulus X ≐ scalarAt s₂.modulus Y)
    (hM : Γ ⊢[PRAAx] le one (scalarAt s₁.mesh X)) (hM' : Γ ⊢[PRAAx] le one (scalarAt s₂.mesh Y))
    (hK : Γ ⊢[PRAAx] le k (scalarAt s₁.cutoff X)) (hK' : Γ ⊢[PRAAx] le k (scalarAt s₂.cutoff Y)) :
    Γ ⊢[PRAAx] le (leftScale s₁ s₂ X Y * numerator (arithmeticCoefficient s₁) (succ k) a b X)
        (rightScale s₁ s₂ X Y * numerator (arithmeticCoefficient s₂) (succ k) a b Y +
          errorScale s₁ s₂ X Y k * hingeMass a b k (fact (scalarAt s₁.cutoff X))) ⋏
      le (rightScale s₁ s₂ X Y * numerator (arithmeticCoefficient s₂) (succ k) a b Y)
        (leftScale s₁ s₂ X Y * numerator (arithmeticCoefficient s₁) (succ k) a b X +
          errorScale s₁ s₂ X Y k * hingeMass a b k (fact (scalarAt s₁.cutoff X))) := by
  have SL := scaled_sum (Γ := Γ) (arithmeticCoefficient s₁) (succ k) (leftScale s₁ s₂ X Y) a b X
  have SR := scaled_sum (Γ := Γ) (arithmeticCoefficient s₂) (succ k) (rightScale s₁ s₂ X Y) a b Y
  have SE := scaled_sum (Γ := Γ) hingeWeight (succ k) (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X))
  have mix1 := PairedSum.sum_mix (Γ := Γ) (body (arithmeticCoefficient s₂)) (body hingeWeight) (succ k)
    (parameters (rightScale s₁ s₂ X Y) a b Y) (parameters (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X)))
  have mix2 := PairedSum.sum_mix (Γ := Γ) (body (arithmeticCoefficient s₁)) (body hingeWeight) (succ k)
    (parameters (leftScale s₁ s₂ X Y) a b X) (parameters (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X)))
  have rows1 : Γ ⊢[PRAAx] le (ap2 (sumF (body (arithmeticCoefficient s₁))) (succ k) (parameters (leftScale s₁ s₂ X Y) a b X))
      (ap2 (sumF (PairedSum.mixB (body (arithmeticCoefficient s₂)) (body hingeWeight))) (succ k)
        (pairT (parameters (rightScale s₁ s₂ X Y) a b Y) (parameters (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X))))) := by
    apply sum_le_params
    ipra_enter [i] with [hd, hq, hM, hM', hK, hK']
      using [subst_inst2, subst_parameters, subst_scalarAt, subst_pairT, subst_ap2, PTm.subst_mul,
        PTm.subst_succ, PTm.subst_zero, leftScale, rightScale, errorScale, meshError]
    exact le_congr (.eqRefl _) (PairedSum.mix_at _ _ _ _ _).eqSymm
      (row_close s₁ s₂ _ _ _ _ _ (var 0) hd hq hM hM' hK hK' (Order.le_of_lt_succ i)).andE₁
  have rows2 : Γ ⊢[PRAAx] le (ap2 (sumF (body (arithmeticCoefficient s₂))) (succ k) (parameters (rightScale s₁ s₂ X Y) a b Y))
      (ap2 (sumF (PairedSum.mixB (body (arithmeticCoefficient s₁)) (body hingeWeight))) (succ k)
        (pairT (parameters (leftScale s₁ s₂ X Y) a b X) (parameters (errorScale s₁ s₂ X Y k) a b (fact (scalarAt s₁.cutoff X))))) := by
    apply sum_le_params
    ipra_enter [i] with [hd, hq, hM, hM', hK, hK']
      using [subst_inst2, subst_parameters, subst_scalarAt, subst_pairT, subst_ap2, PTm.subst_mul,
        PTm.subst_succ, PTm.subst_zero, leftScale, rightScale, errorScale, meshError]
    exact le_congr (.eqRefl _) (PairedSum.mix_at _ _ _ _ _).eqSymm
      (row_close s₁ s₂ _ _ _ _ _ (var 0) hd hq hM hM' hK hK' (Order.le_of_lt_succ i)).andE₂
  exact .andI (le_congr SL (mix1.eqTrans (congrAdd SR SE)) rows1)
    (le_congr SR (mix2.eqTrans (congrAdd SL SE)) rows2)

/-- The ordered gap of a cleared one-sided bound. -/
theorem gap_of {B P₁ P₂ W D : PTm n} (h : Γ ⊢[PRAAx] le (B * P₁) (B * P₂ + W * D))
    (hc : Γ ⊢[PRAAx] le P₂ P₁) : Γ ⊢[PRAAx] le (B * monus P₁ P₂) (W * D) := by
  ipra_le sl h with 𝔞 B * natEq (eq_add_of_le hc)

/-- **Distance of two cleared fractions** from the two cleared one-sided bounds. -/
theorem cleared_distance (P P' KF F KF' F' a b M M' W : PTm n)
    (hKF : Γ ⊢[PRAAx] le one KF) (hF : Γ ⊢[PRAAx] le one F) (hKF' : Γ ⊢[PRAAx] le one KF')
    (hF' : Γ ⊢[PRAAx] le one F') (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M')
    (dir1 : Γ ⊢[PRAAx] le (M * M' * F' * KF' * P) (M * M' * F * KF * P' + W))
    (dir2 : Γ ⊢[PRAAx] le (M * M' * F * KF * P') (M * M' * F' * KF' * P + W)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint P (KF * F * a * b)) (radiusPoint P' (KF' * F' * a * b)) W
      (M * M' * KF * F * KF' * F' * a * b) := by
  have pp := @positive_product n Γ
  have hD : Γ ⊢[PRAAx] le one (KF * F * a * b) := pp _ _ (pp _ _ (pp _ _ hKF hF) ha) hb
  have hD' : Γ ⊢[PRAAx] le one (KF' * F' * a * b) := pp _ _ (pp _ _ (pp _ _ hKF' hF') ha) hb
  have hB : Γ ⊢[PRAAx] le one (M * M' * KF * F * KF' * F' * a * b) :=
    pp _ _ (pp _ _ (pp _ _ (pp _ _ (pp _ _ (pp _ _ (pp _ _ hM hM') hKF) hF) hKF') hF') ha) hb
  have hDD : Γ ⊢[PRAAx] le one ((KF * F * a * b) * (KF' * F' * a * b)) := positive_product _ _ hD hD'
  have h1 : Γ ⊢[PRAAx] le ((M * M' * KF * F * KF' * F' * a * b) * (P * (KF' * F' * a * b)))
      ((M * M' * KF * F * KF' * F' * a * b) * (P' * (KF * F * a * b)) +
        W * ((KF * F * a * b) * (KF' * F' * a * b))) := by
    ipra_le 𝔞 KF * 𝔞 F * 𝔞 KF' * 𝔞 F' * 𝔞 a * 𝔞 b * 𝔞 a * 𝔞 b * sl dir1
  have h2 : Γ ⊢[PRAAx] le ((M * M' * KF * F * KF' * F' * a * b) * (P' * (KF * F * a * b)))
      ((M * M' * KF * F * KF' * F' * a * b) * (P * (KF' * F' * a * b)) +
        W * ((KF * F * a * b) * (KF' * F' * a * b))) := by
    ipra_le 𝔞 KF * 𝔞 F * 𝔞 KF' * 𝔞 F' * 𝔞 a * 𝔞 b * 𝔞 a * 𝔞 b * sl dir2
  have e1 : Γ ⊢[PRAAx] radiusPoint (P * (KF' * F' * a * b)) ((KF * F * a * b) * (KF' * F' * a * b)) ≐
      radiusPoint P (KF * F * a * b) := radius_rescale _ _ _ hD hD'
  have e2 : Γ ⊢[PRAAx] radiusPoint (P' * (KF * F * a * b)) ((KF * F * a * b) * (KF' * F' * a * b)) ≐
      radiusPoint P' (KF' * F' * a * b) :=
    (radius_congr (.eqRefl _) (mul_comm _ _)).eqTrans (radius_rescale _ _ _ hD' hD)
  refine distance_congr e1 e2 (.eqRefl _) (.eqRefl _) ?_
  refine .orE (le_total (P' * (KF * F * a * b)) (P * (KF' * F' * a * b))) ?_ ?_
  · exact same_denominator_distance _ _ _ _ _ hDD.wk hB.wk Prf.hyp0 (gap_of h1.wk Prf.hyp0)
  · exact distance_symmetric _ _ _ _ hB.wk
      (same_denominator_distance _ _ _ _ _ hDD.wk hB.wk Prf.hyp0 (gap_of h2.wk Prf.hyp0))

/-- **The Mellin prime prefixes of two sources.** For equal twist and modulus values, meshes
`M, M' ≥ 1` and cutoffs `K, K' ≥ k`, at `1 ≤ a, b`:
`|normalizedPrefix s₁ a b k X − normalizedPrefix s₂ a b k Y| ≤ 2K'!·E·N / (M M' K! F K'! F' a b)`. -/
theorem prefix_close (s₁ s₂ : SmoothingData) (X Y a b k : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt s₁.twist X ≐ scalarAt s₂.twist Y)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.modulus X ≐ scalarAt s₂.modulus Y)
    (hM : Γ ⊢[PRAAx] le one (scalarAt s₁.mesh X)) (hM' : Γ ⊢[PRAAx] le one (scalarAt s₂.mesh Y))
    (hK : Γ ⊢[PRAAx] le k (scalarAt s₁.cutoff X)) (hK' : Γ ⊢[PRAAx] le k (scalarAt s₂.cutoff Y))
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (normalizedPrefix s₁ a b k X) (normalizedPrefix s₂ a b k Y)
      (errorScale s₁ s₂ X Y k * hingeMass a b k (fact (scalarAt s₁.cutoff X)))
      (scalarAt s₁.mesh X * scalarAt s₂.mesh Y * fact (scalarAt s₁.cutoff X) * fact (scalarAt s₁.horizon X) *
        fact (scalarAt s₂.cutoff Y) * fact (scalarAt s₂.horizon Y) * a * b) := by
  have c := prefix_cleared s₁ s₂ X Y a b k hd hq hM hM' hK hK'
  exact cleared_distance _ _ _ _ _ _ a b _ _ _
    (GammaEulerMesh.factorial_positive _) (GammaEulerMesh.factorial_positive _)
    (GammaEulerMesh.factorial_positive _) (GammaEulerMesh.factorial_positive _) ha hb hM hM' c.andE₁ c.andE₂

#print axioms lam_close
#print axioms row_close
#print axioms prefix_cleared
#print axioms prefix_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsPrefix
