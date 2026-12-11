import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOmittedSpatialPrefix
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierSpatialContinuity

/-! The actual uniform bilateral samples approximate the coarse Gaussian
Fourier quadrature on the same integer endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierSpatialRefinement

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianFourierAlignedSpatialGrid (fine_at coarse_at observation_congr)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierGridTelescope (gridBody gridData subst_gridData)
open GaussianFourierMomentGrid (zeroMoment)
open GaussianFourierOmittedSpatialPrefix (uniformMass omitted_prefix_mass)
open GaussianFourierSpatialContinuity (variationNumerator subst_variationNumerator observation_increment)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_triangle_scaled_left)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (cellDistances refinement)
open QSumTactics (qsum_distance_add_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem refined_cells (negative : Bool) (p R k b C E N J c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J)
    (hd : Γ ⊢[PRAAx] le one d) (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T)
    (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) (step : Γ ⊢[PRAAx] le (k*C) (b*(E*N)))
    (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    let P := (E*N)*J
    let f := gridBody false negative
    Γ ⊢[PRAAx] cellDistances f f N (C*J)
      (gridData p R k b one C E ((C*J)*N) c d) (gridData p R k b one C E N c d)
      (variationNumerator p R c T W (C*J) P) (P*unit p) := by
  intro P f
  ipra_enter [hi] with [hR, hb, hC, hE, hN, hJ, hd, endpoint, cap, step, ratio]
    using [cellDistances, Syn.shift, subst_gridData, subst_variationNumerator, PTm.subst_mul, PTm.subst_add, one]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let F := sh C*sh J
  let K := sh N*sh J
  let P' := (sh E*sh N)*sh J
  let u := quo i F
  let h := rem i F
  let a := K+F*u
  let Δ := lt i (F*sh N) :: Γ.map Fm.shift
  have hP := positive_product (Γ := Δ) _ _ (positive_product _ _ hE hN) hJ
  have hD := positive_product (Γ := Δ) P' (unit (sh p)) hP (unit_positive _)
  have division := div_mod_at (Γ := Δ) (x := i) (Common.pos_of_one_le (positive_product _ _ hC hJ))
  have readIndex : Δ ⊢[PRAAx] a+h ≐ K+i :=
    (by unfold a; ipra_ring : Δ ⊢[PRAAx] a+h ≐ K+(F*u+h)).eqTrans
      (congrAdd (.eqRefl _) division.andE₁.eqSymm)
  change Δ ⊢[PRAAx] one+sh C ≐ sh E*sh T at endpoint
  change Δ ⊢[PRAAx] le (sh k*sh T) (sh R*sh b) at cap
  change Δ ⊢[PRAAx] le (sh k*sh C) (sh b*(sh E*sh N)) at step
  have endIndex : Δ ⊢[PRAAx] K+F*sh N ≐ sh T*P' := by
    unfold K F P'
    ipra_lc 𝔞 (sh N)*𝔞 (sh J)*natEq endpoint
  have spatial : Δ ⊢[PRAAx] le (a+h) (sh T*P') :=
    le_congr readIndex.eqSymm endIndex (add_le_add_left K (le_of_lt hi))
  have phase : Δ ⊢[PRAAx] le (sh k*(a+h)) (sh R*(sh b*P')) := by
    have capP : Δ ⊢[PRAAx] le (sh k*(sh T*P')) (sh R*(sh b*P')) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right P' cap)
    exact le_trans (mul_le_mul_left (sh k) spatial) capP
  have hh : Δ ⊢[PRAAx] le h F := le_of_lt division.andE₂
  have phaseStep : Δ ⊢[PRAAx] le (sh k*h) (sh b*P') := by
    have capF : Δ ⊢[PRAAx] le (sh k*F) (sh b*P') :=
      le_congr (by unfold F; ipra_ring) (by unfold P'; ipra_ring) (mul_le_mul_right (sh J) step)
    exact le_trans (mul_le_mul_left (sh k) hh) capF
  have magnify : Δ ⊢[PRAAx] le (variationNumerator (sh p) (sh R) (sh c) (sh T) (sh W) h P')
      (variationNumerator (sh p) (sh R) (sh c) (sh T) (sh W) F P') := by
    unfold variationNumerator
    ipra_le (𝔞 (num 48*sh c*sh T)+𝔞 (two*(sampleBound (sh R)+three)*sh W))*𝔞 (unit (sh p))*sl hh
  have move := distance_radius_mono_same hD magnify
    (observation_increment negative (sh p) (sh R) (sh k) (sh b) a h P' (sh c) (sh d) (sh T) (sh W)
      hR hb hP hd spatial phase phaseStep ratio)
  have fine := fine_at negative (sh p) (sh R) (sh k) (sh b) (sh C) (sh E) (sh N) (sh J) (sh c) (sh d) i
    hb hC hE hN hJ hd
  have coarse := coarse_at negative (sh p) (sh R) (sh k) (sh b) (sh C) (sh E) (sh N) (sh J) (sh c) (sh d) u
    hb hE hN hJ hd
  simpa only [P, f, sh, i, u, F, P', one, Syn.shift, PTm.subst_mul] using distance_congr
    (fine.eqTrans (observation_congr negative (sh p) (sh R) (sh k) (sh b) (sh c) (sh d) readIndex.eqSymm (.eqRefl _))).eqSymm
    coarse.eqSymm (.eqRefl _) (.eqRefl _) move

/-- Quantitative spatial alignment of each half of the original quadrature. -/
theorem refined_half (negative : Bool) (p R k b C E N J c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (cap : Γ ⊢[PRAAx] le (k*T) (R*b))
    (step : Γ ⊢[PRAAx] le (k*C) (b*(E*N))) (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    let P := (E*N)*J
    Γ ⊢[PRAAx] distanceBounded (zeroMoment negative p R k b one C E ((C*J)*N) c d)
      (zeroMoment negative p R k b one C E N c d) (C*variationNumerator p R c T W (C*J) P) (E*(P*unit p)) := by
  intro P
  exact refinement _ _ _ _ _ _ _ _ _ _ hN (positive_product _ _ hC hJ) hE
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hE hN) hJ) (unit_positive _))
    (refined_cells negative p R k b C E N J c d T W hR hb hC hE hN hJ hd endpoint cap step ratio)

/-- The full uniform mass differs from the literal original coarse
mass only by the omitted prefix and the two spatial refinement errors. -/
theorem uniform_to_original_mass (p R k b C E N J c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (cap : Γ ⊢[PRAAx] le (k*T) (R*b))
    (step : Γ ⊢[PRAAx] le (k*C) (b*(E*N))) (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    let P := (E*N)*J
    let D := P*unit p
    Γ ⊢[PRAAx] distanceBounded (uniformMass p R k b P T c d) (mass p R k b one C E N c d)
      (num 12*D+two*(C*variationNumerator p R c T W (C*J) P)) (E*D) := by
  intro P D
  have hD := positive_product (Γ := Γ) P (unit p)
    (positive_product _ _ (positive_product _ _ hE hN) hJ) (unit_positive p)
  have omitted := omitted_prefix_mass p R k b C E N J c d T hR hb hC hE hN hJ hd endpoint cap
  have refineSum := qsum_distance_add_same (positive_product _ _ hE hD)
    (refined_half false p R k b C E N J c d T W hR hb hC hE hN hJ hd endpoint cap step ratio)
    (refined_half true p R k b C E N J c d T W hR hb hC hE hN hJ hd endpoint cap step ratio)
  have refined := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] E*D ≐ D*E) refineSum
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold D P; ipra_ring) (by unfold D P; ipra_ring)
    (distance_triangle_scaled_left hE hD omitted refined)

#print axioms uniform_to_original_mass

end LeanProofs.IPRA.Analysis.GaussianFourierSpatialRefinement
