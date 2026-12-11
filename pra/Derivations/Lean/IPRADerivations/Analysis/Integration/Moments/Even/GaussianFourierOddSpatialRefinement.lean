import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddAlignedSpatialGrid

/-! The signed first-moment mesh approximates the original coarse
odd Fourier quadrature, with explicit prefix and refinement errors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddSpatialRefinement

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianEulerExponentCompactBounds (fraction_bound negative_distance)
open GaussianFourierOmittedSpatialPrefix (observation_bound_six)
open GaussianFourierAlignedSpatialGrid (uniformData subst_uniformData fine_mesh_weight)
open GaussianFourierFrequencyRecurrence (moment)
open GaussianFourierGridTelescope (gridData subst_gridData)
open GaussianFourierMomentGrid (firstBody firstMoment)
open GaussianFourierOddAlignedSpatialGrid (firstUniformBody first_uniform_at fine_first_at coarse_first_at fine_first_quadrature_suffix)
open GaussianFourierOddSpatialContinuity
  (firstVariation subst_firstVariation first_observation_bound first_observation_increment first_observation_congr)
open GaussianFourierSpatialContinuity (variationNumerator)
open GaussianNameRingLaws (three)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_scaled_left)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (positive_product qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one)
open GaussianRationalRiemannRefinement (weight weight_bound cellDistances refinement)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianUniformFiniteSumBound (uniform_sum_bound)
open QSumTactics (qsum_distance_add_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def firstUniformHalf (negative : Bool) (p R k b P T c d : PTm n) : PTm n :=
  qmul (weight one one P) (sum (firstUniformBody negative) (P*T) (uniformData p R k b P c d))

def uniformMoment (p R k b P T c d : PTm n) : PTm n :=
  qsub (firstUniformHalf false p R k b P T c d) (firstUniformHalf true p R k b P T c d)

private theorem uniform_prefix_bound (negative : Bool) (p R k b P T c d n₀ : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (prefixCount : Γ ⊢[PRAAx] le n₀ (P*T)) (unitSpan : Γ ⊢[PRAAx] le n₀ P)
    (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) :
    Γ ⊢[PRAAx] bounded (sum (firstUniformBody negative) n₀ (uniformData p R k b P c d)) (n₀*num 6) one := by
  apply uniform_sum_bound _ _ _ _ _ (le_refl one)
  ipra_enter [hi] with [hR, hb, hP, hd, prefixCount, unitSpan, cap] using [Syn.shift, subst_uniformData, PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  have front := fraction_bound i (sh P) one hP
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (le_of_lt hi) unitSpan))
  have bound := bounded_product_one front
    (observation_bound_six negative (sh p) (sh R) (sh k) (sh b) (sh P) (sh T) (sh c) (sh d) i
      hR hb hP hd (le_trans (le_of_lt hi) prefixCount) cap)
  exact bound_congr (first_uniform_at negative (sh p) (sh R) (sh k) (sh b) (sh P) (sh c) (sh d) i).eqSymm
    (one_mul _) (.eqRefl _) bound

/-- The uniform half-grid and its exactly aligned fine quadrature
are within the bound for the omitted interval of length `1/E`. -/
private theorem omitted_prefix_first_half (negative : Bool) (p R k b C E N J c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) :
    let P := (E*N)*J
    Γ ⊢[PRAAx] distanceBounded (firstUniformHalf negative p R k b P T c d)
      (firstMoment negative p R k b one C E ((C*J)*N) c d) (num 6) E := by
  intro P
  let A := N*J
  let B := (C*J)*N
  let f := firstUniformBody negative
  let x := uniformData p R k b P c d
  let L := sum f A x
  let Q := sum (offB f) B (pairT A x)
  let m := weight one one P
  let a := qmul m L
  let q := qmul m Q
  have hP := positive_product (Γ := Γ) (E*N) J (positive_product _ _ hE hN) hJ
  have hm := positive_product (Γ := Γ) one P (le_refl one) hP
  have count : Γ ⊢[PRAAx] P*T ≐ A+B := by unfold P A B; ipra_lc -(Groth.ι (LeanProofs.IPRA.Q.mk Γ N)*Groth.ι (LeanProofs.IPRA.Q.mk Γ J))*natEq endpoint
  have left := (qmul_congr (.eqRefl m) ((sum_index_congr f count (.eqRefl x)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split f A B x))).eqTrans (qmul_add m L Q)
  have fine := (fine_first_quadrature_suffix negative p R k b C E N J c d hb hC hE hN hJ hd).eqTrans
    (qmul_congr (fine_mesh_weight C E N J hC hE hN hJ) (.eqRefl Q))
  have cut : Γ ⊢[PRAAx] qsub (firstUniformHalf negative p R k b P T c d)
      (firstMoment negative p R k b one C E B c d) ≐ a :=
    (qsub_congr left fine).eqTrans ((qsub_congr (qadd_commutative a q) (.eqRefl q)).eqTrans
      (qadd_sub_cancel q a (qmul_canonical _ _)))
  have capL := uniform_prefix_bound negative p R k b P T c d A hR hb hP hd
    (le_congr (.eqRefl _) count.eqSymm (le_add_right A B))
    (le_congr (one_mul A) (by unfold P A; ipra_ring) (mul_le_mul_right A hE)) cap
  have size := bounded_product m L one (one*P) (A*num 6) one hm (le_refl one) (weight_bound one one P (le_refl one) hP) capL
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hm (le_refl one)) hE
    (le_of_eq_add (d := zero) (by unfold P A; ipra_ring)) (bound_congr cut.eqSymm (.eqRefl _) (.eqRefl _) size)

private theorem refined_first_cells (negative : Bool) (p R k b C E N J c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J)
    (hd : Γ ⊢[PRAAx] le one d) (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T)
    (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) (step : Γ ⊢[PRAAx] le (k*C) (b*(E*N)))
    (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    let P := (E*N)*J
    let f := firstBody negative
    Γ ⊢[PRAAx] cellDistances f f N (C*J)
      (gridData p R k b one C E ((C*J)*N) c d) (gridData p R k b one C E N c d)
      (firstVariation p R c T W (C*J) P) (P*unit p) := by
  intro P f
  ipra_enter [hi] with [hR, hb, hC, hE, hN, hJ, hd, endpoint, cap, step, ratio]
    using [cellDistances, Syn.shift, subst_gridData, subst_firstVariation, PTm.subst_mul, PTm.subst_add, one]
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
  have magnify : Δ ⊢[PRAAx] le (firstVariation (sh p) (sh R) (sh c) (sh T) (sh W) h P')
      (firstVariation (sh p) (sh R) (sh c) (sh T) (sh W) F P') := by
    unfold firstVariation variationNumerator
    ipra_le (𝔞 (sh T)*(𝔞 (num 48*sh c*sh T)+𝔞 (two*(sampleBound (sh R)+three)*sh W))+6)*𝔞 (unit (sh p))*sl hh
  have move := distance_radius_mono_same hD magnify
    (first_observation_increment negative (sh p) (sh R) (sh k) (sh b) a h P' (sh c) (sh d) (sh T) (sh W)
      hR hb hP hd spatial phase cap phaseStep ratio)
  have fine := fine_first_at negative (sh p) (sh R) (sh k) (sh b) (sh C) (sh E) (sh N) (sh J) (sh c) (sh d) i
    hb hC hE hN hJ hd
  have coarse := coarse_first_at negative (sh p) (sh R) (sh k) (sh b) (sh C) (sh E) (sh N) (sh J) (sh c) (sh d) u
    hb hE hN hJ hd
  simpa only [P, f, sh, i, u, F, P', one, Syn.shift, PTm.subst_mul] using distance_congr
    (fine.eqTrans (first_observation_congr negative (sh p) (sh R) (sh k) (sh b) (sh c) (sh d) readIndex.eqSymm (.eqRefl _))).eqSymm
    coarse.eqSymm (.eqRefl _) (.eqRefl _) move

/-- Quantitative spatial alignment of each half of the original quadrature. -/
theorem refined_first_half (negative : Bool) (p R k b C E N J c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (cap : Γ ⊢[PRAAx] le (k*T) (R*b))
    (step : Γ ⊢[PRAAx] le (k*C) (b*(E*N))) (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    let P := (E*N)*J
    Γ ⊢[PRAAx] distanceBounded (firstMoment negative p R k b one C E ((C*J)*N) c d)
      (firstMoment negative p R k b one C E N c d) (C*firstVariation p R c T W (C*J) P) (E*(P*unit p)) := by
  intro P
  exact refinement _ _ _ _ _ _ _ _ _ _ hN (positive_product _ _ hC hJ) hE
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hE hN) hJ) (unit_positive _))
    (refined_first_cells negative p R k b C E N J c d T W hR hb hC hE hN hJ hd endpoint cap step ratio)

/-- The full uniform mass differs from the literal original coarse
mass only by the omitted prefix and the two spatial refinement errors. -/
theorem uniform_to_original_moment (p R k b C E N J c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (cap : Γ ⊢[PRAAx] le (k*T) (R*b))
    (step : Γ ⊢[PRAAx] le (k*C) (b*(E*N))) (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    let P := (E*N)*J
    let D := P*unit p
    Γ ⊢[PRAAx] distanceBounded (uniformMoment p R k b P T c d) (moment p R k b one C E N c d)
      (num 12*D+two*(C*firstVariation p R c T W (C*J) P)) (E*D) := by
  intro P D
  have hD := positive_product (Γ := Γ) P (unit p)
    (positive_product _ _ (positive_product _ _ hE hN) hJ) (unit_positive p)
  have front := omitted_prefix_first_half false p R k b C E N J c d T hR hb hC hE hN hJ hd endpoint cap
  have back := omitted_prefix_first_half true p R k b C E N J c d T hR hb hC hE hN hJ hd endpoint cap
  have omitted := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 6+num 6 ≐ num 12) (.eqRefl _)
    (qsum_distance_add_same hE front (negative_distance _ _ _ _ hE back))
  have hED := positive_product (Γ := Γ) E D hE hD
  have first := refined_first_half false p R k b C E N J c d T W hR hb hC hE hN hJ hd endpoint cap step ratio
  have last := refined_first_half true p R k b C E N J c d T W hR hb hC hE hN hJ hd endpoint cap step ratio
  have refineSum := qsum_distance_add_same hED first (negative_distance _ _ _ _ hED last)
  have refined := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] E*D ≐ D*E) refineSum
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold D P; ipra_ring) (by unfold D P; ipra_ring)
    (distance_triangle_scaled_left hE hD omitted refined)

#print axioms uniform_to_original_moment

end LeanProofs.IPRA.Analysis.GaussianFourierOddSpatialRefinement
