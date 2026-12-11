import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierAlignedSpatialGrid
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseNorm
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalIncrement

/-! Inserting the left prefix omitted by the original Gaussian panel
schedule incurs an error proportional to its physical width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOmittedSpatialPrefix

open_ipra
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianFourierAlignedSpatialGrid (uniformBody uniformData uniform_at subst_uniformData fine_quadrature_suffix fine_mesh_weight)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierMomentGrid (zeroMoment)
open GaussianFourierPhaseNorm (phase_bound_three)
open GaussianFourierProductCell (observation)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (qmul positive_product qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one)
open GaussianRationalRiemannRefinement (leftSum weight weight_bound)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open QSumTactics (qsum_distance_add_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def uniformHalf (negative : Bool) (p R k b P T c d : PTm n) : PTm n :=
  qmul (weight one one P) (sum (uniformBody negative) (P*T) (uniformData p R k b P c d))

def uniformMass (p R k b P T c d : PTm n) : PTm n :=
  GaussianRationalHorner.qadd (uniformHalf false p R k b P T c d) (uniformHalf true p R k b P T c d)

theorem observation_bound_six (negative : Bool) (p R k b P T c d i : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] le i (P*T)) (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) :
    Γ ⊢[PRAAx] bounded (observation negative p R k b i P c d) (num 6) one := by
  have hD := positive_product (Γ := Γ) d (P*P) hd (positive_product _ _ hP hP)
  have hB := positive_product (Γ := Γ) b P hb hP
  have upper : Γ ⊢[PRAAx] le (k*i) (R*(b*P)) := le_trans (mul_le_mul_left k hi)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right P cap))
  have pBound := phase_bound_three negative p R (k*i) (b*P) hR hB upper
  have gBound := observation_bound p (c*(i*i)) (d*(P*P)) hD
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (bounded_product_one gBound pBound)

private theorem uniform_prefix_bound (negative : Bool) (p R k b P T c d n₀ : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (prefixCount : Γ ⊢[PRAAx] le n₀ (P*T)) (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) :
    Γ ⊢[PRAAx] bounded (sum (uniformBody negative) n₀ (uniformData p R k b P c d)) (n₀*num 6) one := by
  apply uniform_sum_bound _ _ _ _ _ (le_refl one)
  ipra_enter [hi] with [hR, hb, hP, hd, prefixCount, cap] using [Syn.shift, subst_uniformData, PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  exact bound_congr (uniform_at negative (sh p) (sh R) (sh k) (sh b) (sh P) (sh c) (sh d) i).eqSymm
    (.eqRefl _) (.eqRefl _)
    (observation_bound_six negative (sh p) (sh R) (sh k) (sh b) (sh P) (sh T) (sh c) (sh d) i
      hR hb hP hd (le_trans (le_of_lt hi) prefixCount) cap)

/-- The uniform half-grid and its exactly aligned fine quadrature
are within the bound for the omitted interval of length `1/E`. -/
theorem omitted_prefix_half (negative : Bool) (p R k b C E N J c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) :
    let P := (E*N)*J
    Γ ⊢[PRAAx] distanceBounded (uniformHalf negative p R k b P T c d)
      (zeroMoment negative p R k b one C E ((C*J)*N) c d) (num 6) E := by
  intro P
  let A := N*J
  let B := (C*J)*N
  let f := uniformBody negative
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
  have fine := (fine_quadrature_suffix negative p R k b C E N J c d hb hC hE hN hJ hd).eqTrans
    (qmul_congr (fine_mesh_weight C E N J hC hE hN hJ) (.eqRefl Q))
  have cut : Γ ⊢[PRAAx] qsub (uniformHalf negative p R k b P T c d)
      (zeroMoment negative p R k b one C E B c d) ≐ a :=
    (qsub_congr left fine).eqTrans ((qsub_congr (qadd_commutative a q) (.eqRefl q)).eqTrans
      (qadd_sub_cancel q a (qmul_canonical _ _)))
  have capL := uniform_prefix_bound negative p R k b P T c d A hR hb hP hd
    (le_congr (.eqRefl _) count.eqSymm (le_add_right A B)) cap
  have size := bounded_product m L one (one*P) (A*num 6) one hm (le_refl one) (weight_bound one one P (le_refl one) hP) capL
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hm (le_refl one)) hE
    (le_of_eq_add (d := zero) (by unfold P A; ipra_ring)) (bound_congr cut.eqSymm (.eqRefl _) (.eqRefl _) size)

/-- The same insertion estimate on both halves of the literal grid. -/
theorem omitted_prefix_mass (p R k b C E N J c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) :
    Γ ⊢[PRAAx] distanceBounded (uniformMass p R k b ((E*N)*J) T c d)
      (mass p R k b one C E ((C*J)*N) c d) (num 12) E :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (qsum_distance_add_same hE (omitted_prefix_half false p R k b C E N J c d T hR hb hC hE hN hJ hd endpoint cap)
      (omitted_prefix_half true p R k b C E N J c d T hR hb hC hE hN hJ hd endpoint cap))

#print axioms omitted_prefix_mass

end LeanProofs.IPRA.Analysis.GaussianFourierOmittedSpatialPrefix
