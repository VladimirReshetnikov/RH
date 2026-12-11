import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussUnitEnergy
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Residue estimates remain valid after weighting by the literal
inducing character, with its actual finite-sample radius. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedResidueSum

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelSampleProduct (sample_radius)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody sum_multiply)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GeneratedExponentTables (count subst_count)
open QSumTactics (qsum_distance_bounded qsum_read_mul_left)
open TwistThetaGaussUnitEnergy (sampleRadius)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (q o d c x : PTm n) : PTm n := pairT (pairT (pairT q o) (pairT d c)) x
ipra_subst input

def body (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  qmul (nativeTwist (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (var 0))
    (inst2 f (var 0) (sndT (var 1)))

theorem body_at (f : PTm 2) (q o d c x r : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) r (input q o d c x) ≐ qmul (nativeTwist q o d c r) (inst2 f r x) := by
  let y := input q o d c x
  change Γ ⊢[PRAAx] Syn.subst ![r,y] (body f) ≐ _
  simp only [body, subst_inst2, subst_qmul, subst_nativeTwist, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hq : Γ ⊢[PRAAx] fstT (fstT (fstT y)) ≐ q := by ipra_pair_simp using [y, input]
  have ho : Γ ⊢[PRAAx] sndT (fstT (fstT y)) ≐ o := by ipra_pair_simp using [y, input]
  have hd : Γ ⊢[PRAAx] fstT (sndT (fstT y)) ≐ d := by ipra_pair_simp using [y, input]
  have hc : Γ ⊢[PRAAx] sndT (sndT (fstT y)) ≐ c := by ipra_pair_simp using [y, input]
  refine GaussianRationalSyntheticDivision.qmul_congr ?_ (congrInst2 f (.eqRefl r) (snd_pair _ _))
  ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hq, ho, hd, hc, .eqRefl r] using [subst_nativeTwist]

def weightedSum (f : PTm 2) (q o d c x : PTm n) : PTm n :=
  sum (body f) (q*d) (input q o d c x)
ipra_subst weightedSum

theorem character_bound (q o d c r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] bounded (nativeTwist q o d c r) sampleRadius one :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (character_unit d r) (sample_radius q o c r hq ho))

def rowDistances (f g : PTm 2) (P x y A D : PTm n) : Fm PTm n :=
  let s (t : PTm n) := Syn.shift t
  .all (lt (var 0) (s P) ⟶ distanceBounded (inst2 f (var 0) (s x)) (inst2 g (var 0) (s y)) (s A) (s D))
ipra_subst rowDistances [subst_distanceBounded, subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem compare (f g : PTm 2) (q o d c x y A D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] rowDistances f g (q*d) x y A D) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum f q o d c x) (weightedSum g q o d c y) ((q*d)*(sampleRadius*A)) D := by
  unfold weightedSum
  refine qsum_distance_bounded _ _ _ _ _ _ _ hD ?_
  ipra_enter [hr] with [hq, ho, hD, rows] using
    [subst_input, subst_rowDistances, subst_count, sampleRadius, pw, subst_ap2, PTm.subst_num]
  ipra_scope r sh Δ shifting [q,o,d,c,x,y,A,D]
  unfold rowDistances at rows
  ipra_specialize rows at r as comparison with [hr] using [subst_distanceBounded, subst_inst2]
  have near := distance_mul_left_one hD (character_bound q' o' d' c' r hq ho) comparison
  exact distance_congr (body_at f q' o' d' c' x' r).eqSymm (body_at g q' o' d' c' y' r).eqSymm
    (.eqRefl _) (.eqRefl _) near

theorem pull_factor (f : PTm 2) (q o d c x a : PTm n) :
    Γ ⊢[PRAAx] weightedSum (multiplyBody f) q o d c (pairT a x) ≐ qmul a (weightedSum f q o d c x) := by
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody (body f)) (q*d) (pairT a (input q o d c x))).eqTrans
    (sum_multiply (body f) a (q*d) (input q o d c x))
  unfold weightedSum
  ipra_qsum_congr [_live] using [subst_input, subst_pairT]
  ipra_scope r sh Δ shifting [q,o,d,c,x,a]
  have read := body_at (Γ := Δ) (multiplyBody f) q' o' d' c' (pairT a' x') r
  have e := GaussianRationalSyntheticDivision.qmul_congr (Γ := Δ) (.eqRefl (nativeTwist q' o' d' c' r))
    (qsum_read_mul_left f a' r x' (.eqRefl _))
  have right := GaussianRationalSyntheticDivision.qmul_congr (.eqRefl a') (body_at (Γ := Δ) f q' o' d' c' x' r)
  refine read.eqTrans (e.eqTrans (?_ : Δ ⊢[PRAAx] _ ≐ _))
  exact (show Δ ⊢[PRAAx] qmul (nativeTwist q' o' d' c' r) (qmul a' (inst2 f r x')) ≐
    qmul a' (qmul (nativeTwist q' o' d' c' r) (inst2 f r x')) by ipra_gauss_eq).eqTrans right.eqSymm

#print axioms compare
#print axioms pull_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedResidueSum
