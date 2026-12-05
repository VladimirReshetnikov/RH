import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEntryCoefficient

/-! Read the negative first-row column of the exact geometric recurrence.
Its extra prime multiplier loses one geometric root step at the crossing. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNegativeEntry

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge
  (crossing primeHinge negativeBody geometric_column_summand prime_entry_power_bracket prime_entry_rounding)
open PrimeRemainderEntryCoefficient (normalizedWeight)
open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open RationalGaussianEmbedding (embed native embed_from_representation embed_canonical subst_embed)
open ComplexLogarithmRemainder (oneCode mul scale eval_re_code eval_im_code normSq normSq_scale normSq_one)
open GaussianRootAlgebra (equal_of_values re_mul im_mul re_sub im_sub re_scale im_scale re_one im_one sub)
open GaussianRationalHorner
  (qmul qmul_represents canonical_unique qmul_canonical represents_congr positive_product ofGaussian_represents)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRationalMetric (qsub_represents distanceBounded bounded_of_cleared)
open GaussianRationalReciprocal (qone qone_represents_scaled)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The multiplier n r^(e j) at the first occupied row. -/
def negativeFactor (j S e t : PTm n) : PTm n :=
  embed (fraction (t*pw (pw S e) j) (pw (pw (succ S) e) j))

/-- The normalized weight of the original negative entry. -/
def negativeWeight (j S e t : PTm n) : PTm n :=
  embed (fraction (t*pw (S*pw S e) j) (pw (succ S*pw (succ S) e) j))

ipra_subst negativeWeight [subst_embed,subst_fraction]

theorem negative_weight_factor (j S e t : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (normalizedWeight j S) (negativeFactor j S e t) ≐ negativeWeight j S e t := by
  let U := pw (succ S) e
  let V := pw S e
  let B := pw (succ S) j
  let Q := pw U j
  let R := pw (succ S*U) j
  let p := pw S j
  let q := t*pw V j
  let r := t*pw (S*V) j
  let a := native (ZT.ofNat p)
  let b := native (ZT.ofNat q)
  let c := native (ZT.ofNat r)
  have hS' := le_trans hS (le_succ_self S)
  have hU := pw_one_le hS' e
  have hB := pw_one_le hS' j
  have hQ := pw_one_le hU j
  have hR := pw_one_le (positive_product _ _ hS' hU) j
  have hNumerator : Γ ⊢[PRAAx] p*q ≐ r :=
    (by dsimp only [p,q]; ipra_ring : Γ ⊢[PRAAx] p*q ≐ t*(pw S j*pw V j)).eqTrans
      (congrMul (.eqRefl _) (pw_mul_bases S V j).eqSymm)
  have cval : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (mul a b) c := by
    have hEq := natEq hNumerator
    apply equal_of_values
    · simp only [a,b,c,native,re_mul,eval_re_code,eval_im_code,ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_zero,map_zero]
      simp only [LeanProofs.IPRA.Q.mk_mul,map_mul] at hEq
      linear_combination hEq
    · simp only [a,b,c,native,im_mul,eval_re_code,eval_im_code,ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_zero,map_zero]
      ring
  have prod := qmul_represents (normalizedWeight j S) (negativeFactor j S e t) a b B Q hB hQ
    (embed_from_representation _ _ _ (fraction_represents p B hB))
    (embed_from_representation _ _ _ (fraction_represents q Q hQ))
  exact canonical_unique _ _ c R (qmul_canonical _ _) (embed_canonical _) hR
    (represents_congr (.eqRefl _) cval (pw_mul_bases (succ S) U j).eqSymm prod)
    (embed_from_representation _ _ _ (fraction_represents r R hR))

/-- The negative multiplier's shortfall from one is at most e/(S+1)
at the actual first occupied row. -/
theorem negative_factor_error (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let s := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    Γ ⊢[PRAAx] distanceBounded qone (negativeFactor j s e (scalarAt p x)) e (succ s) := by
  intro j s e
  let U := pw (succ s) e
  let V := pw s e
  let B := scalarAt p x*pw V j
  let Q := pw U j
  let d := monus Q B
  let Z := native (ZT.ofNat B)
  let W := scale d oneCode
  let q := negativeFactor j s e (scalarAt p x)
  have hQ : Γ ⊢[PRAAx] le one Q := pw_one_le (pw_one_le (le_trans hS (le_succ_self _)) e) j
  have enc := (prime_entry_power_bracket grid horizon p x hp hj).andE₁
  have hBQ : Γ ⊢[PRAAx] le B Q :=
    le_congr (congrMul (.eqRefl _) (pw_pow s e j).eqSymm) (pw_pow (succ s) e j).eqSymm enc
  have ed : Γ ⊢[PRAAx] Q ≐ B+d := eq_add_of_le hBQ
  have rep := qsub_represents qone q (scale Q oneCode) Z Q hQ
    (qone_represents_scaled Q) (embed_from_representation _ _ _ (fraction_represents B Q hQ))
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (sub (scale Q oneCode) Z) W := by
    have eq := natEq ed
    apply equal_of_values
    · simp only [W,Z,native,re_sub,re_scale,re_one,eval_re_code,ZT.toZ_ofNat]
      simp only [LeanProofs.IPRA.Q.mk_add,map_add] at eq
      linear_combination eq
    · simp only [W,Z,native,im_sub,im_scale,im_one,eval_im_code,ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_zero,map_zero]
      ring
  have norm : Γ ⊢[PRAAx] normSq W ≐ d*d :=
    (normSq_scale d oneCode).eqTrans
      ((congrMul (.eqRefl _) normSq_one).eqTrans (Common.mul_one_right _))
  have hh : Γ ⊢[PRAAx] le (succ s*d) (e*Q) := prime_entry_rounding grid horizon p x hS ha hp hj
  refine bounded_of_cleared _ W Q e (succ s) hQ (Common.one_le_succ s)
    (represents_congr (.eqRefl _) same (.eqRefl _) rep) ?_
  have sq : Γ ⊢[PRAAx] le ((succ s*d)*(succ s*d)) ((e*Q)*(e*Q)) :=
    le_trans (mul_le_mul_right (succ s*d) hh) (mul_le_mul_left (e*Q) hh)
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (succ s*d)*(succ s*d) ≐ (succ s*succ s)*(d*d)).eqTrans
      (congrMul (.eqRefl _) norm.eqSymm)) (by ipra_ring) sq

/-- Read the original negative column on its full common denominator.
The removed gamma mass is exactly the same one for both signs. -/
theorem negative_entry_column (grid : Grid) (horizon p : PTm 1) (j x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hj : Γ ⊢[PRAAx] le j (scalarAt horizon x)) :
    let h := primeHinge grid horizon p
    let S := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let U := pw (succ S) e
    let A := succ S*U
    let H := scalarAt horizon x
    let k := scalarAt grid.order x
    Γ ⊢[PRAAx]
      qmul (naturalPoint (pw j k)) (negativeWeight j S e (scalarAt p x)) ≐
      embed (fraction (inst2 (negativeBody h) j x) (num 9*pw A H)) := by
  intro h S e U A H k
  let V := pw S e
  let t := scalarAt p x
  let P := t*pw (S*V) j
  let Q := pw A j
  let C := num 9*pw A (monus H j)
  let Z := num 9*pw A H
  let jPower := pw j k
  let a := native (ZT.ofNat jPower)
  let b := native (ZT.ofNat P)
  let c := native (ZT.ofNat (inst2 (negativeBody h) j x))
  let row := qmul (naturalPoint jPower) (negativeWeight j S e t)
  have bA := le_trans hS (le_succ_self S)
  have hA := positive_product _ _ bA (pw_one_le bA e)
  have hQ := pw_one_le hA j
  have hZ := positive_product (num 9) (pw A H) (Common.one_le_succ (num 8)) (pw_one_le hA H)
  have split := (eq_add_of_le hj).eqSymm
  have hz : Γ ⊢[PRAAx] (one*Q)*C ≐ Z :=
    (by dsimp only [Q,C]; ipra_ring : Γ ⊢[PRAAx] (one*Q)*C ≐ num 9*(pw A j*pw A (monus H j))).eqTrans
      (congrMul (.eqRefl _) ((pw_add A j (monus H j)).eqSymm.eqTrans (congrAp2 powF split (.eqRefl _))))
  have coord := qmul_represents (naturalPoint jPower) (negativeWeight j S e t) a b one Q (le_refl one) hQ
    (ofGaussian_represents _ _ (le_refl one))
    (embed_from_representation _ _ _ (fraction_represents P Q hQ))
  have full := rescale_to row _ _ C Z coord hz
  have hu : scalarAt h.largeBase x = U := by
    simp only [h,U,S,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
  have hv : scalarAt h.smallBase x = V := by
    simp only [h,V,S,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
  have rr := (geometric_column_summand (Γ := Γ) grid horizon p j x).andE₂
  rw [hu,hv] at rr
  have rc : Γ ⊢[PRAAx] inst2 (negativeBody h) j x ≐ C*(jPower*P) :=
    rr.eqTrans (by dsimp only [C,jPower,P,A,H,k,t,S]; ipra_ring)
  have cv : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale C (mul a b)) c := by
    have eq := natEq rc
    apply equal_of_values
    · simp only [a,b,c,native,re_scale,re_mul,eval_re_code,eval_im_code,
        ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_zero,map_zero]
      simp only [LeanProofs.IPRA.Q.mk_mul,map_mul] at eq
      linear_combination -eq
    · simp only [a,b,c,native,im_scale,im_mul,eval_re_code,eval_im_code,
        ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_zero,map_zero]
      ring
  exact canonical_unique _ _ c Z (qmul_canonical _ _) (embed_canonical _) hZ
    (represents_congr (.eqRefl _) cv (.eqRefl _) full)
    (embed_from_representation _ _ _ (fraction_represents _ _ hZ))

open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderGeometricHinge (prime_entry_dirichlet_weight)

/-- Keep the exact positive geometric weight in the one-step negative
loss. No terminal cutoff or maximum logarithm enters this bound. -/
theorem negative_weight_relative_error (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let s := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    Γ ⊢[PRAAx] distanceBounded (normalizedWeight j s) (negativeWeight j s e (scalarAt p x))
      (e*pw s j) (succ s*pw (succ s) j) := by
  intro j s e
  let a := pw s j
  let b := pw (succ s) j
  let w := normalizedWeight j s
  let r := negativeFactor j s e (scalarAt p x)
  have hb : Γ ⊢[PRAAx] le one b := pw_one_le (le_trans hS (le_succ_self s)) j
  have hS' : Γ ⊢[PRAAx] le one (succ s) := Common.one_le_succ s
  have bw : Γ ⊢[PRAAx] bounded w a b :=
    bounded_of_same_denominator hb (embed_from_representation _ _ _ (fraction_represents a b hb))
      (le_congr (GaussianDominantPairAlgebra.radius_numerator_norm a).eqSymm (.eqRefl _) (le_refl (a*a)))
  have er := distance_mul_left hb hS' bw (negative_factor_error grid horizon p x hS ha hp hj)
  exact distance_congr (qmul_one_right w (embed_canonical _)) (negative_weight_factor j s e (scalarAt p x) hS)
    (mul_comm a e) (mul_comm b (succ s)) er

/-- Bound the relative entry loss by the decaying original Dirichlet
weight and one upward rounding unit, before multiplying by the original
harmonic Mangoldt coefficient. -/
theorem negative_weight_sampled_error (grid : Grid) (horizon p : PTm 1) (x K : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let s := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let t := scalarAt p x
    let w := rootWeight K (succ e) e t
    Γ ⊢[PRAAx] distanceBounded (normalizedWeight j s) (negativeWeight j s e t)
      (e*t*succ w) (succ s*unit K) := by
  intro j s e t w
  have hs : Γ ⊢[PRAAx] le one (succ s) := Common.one_le_succ s
  have hB : Γ ⊢[PRAAx] le one (succ s*pw (succ s) j) :=
    positive_product _ _ hs (pw_one_le hs j)
  have hD : Γ ⊢[PRAAx] le one (succ s*unit K) := positive_product _ _ hs (unit_positive K)
  have h : Γ ⊢[PRAAx] le (unit K*pw s j) (succ w*t*pw (succ s) j) :=
    (prime_entry_dirichlet_weight grid horizon p x K hS ha hp hj).andE₁
  have fit : Γ ⊢[PRAAx] le ((e*pw s j)*(succ s*unit K)) ((e*t*succ w)*(succ s*pw (succ s) j)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (e*succ s) h)
  exact distance_radius_mono _ _ _ _ _ _ hB hD fit
    (negative_weight_relative_error grid horizon p x hS ha hp hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNegativeEntry
