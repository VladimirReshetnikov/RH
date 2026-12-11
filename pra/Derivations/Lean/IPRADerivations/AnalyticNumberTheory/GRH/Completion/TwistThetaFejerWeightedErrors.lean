import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalKernelMajorant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerNormalizedMean

/-! The average of the weighted errors is bounded by the actual kernel
mass times the local error plus the uniform far allowance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerWeightedErrors

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (canonical positive_product qadd qmul)
open GaussianRationalKernelMajorant (embed_majorized embed_bound_of_le)
open GaussianRationalMetric (bounded)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_as_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product bounded_sum bound_congr)
open GaussianRationalRiemannRefinement (constantBody constant_sum weight subst_weight weight_repetition)
open GaussianRationalSumMajorant (termsMajorized sum_majorized majorant_bound majorized_multiply)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open QSumTactics (qsum_compile_add qsum_compile_mul_left qsum_read_add qsum_read_mul_left)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalGaussianEmbedding (embed subst_embed embed_add embed_multiply embed_canonical)
open RationalGaussianRealPart (embedBody embed_sum)
open TwistThetaFejerNormalizedMean (unit_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (x α β : PTm n) : PTm n := pairT x (pairT α β)
ipra_subst data

def majorantBody (k : PTm 2) : PTm 2 :=
  let x := var 1
  add (multiply (fstT (sndT x)) (inst2 k (var 0) (fstT x))) (sndT (sndT x))

private theorem majorant_at (k : PTm 2) (i x α β : PTm n) : Γ ⊢[PRAAx]
    inst2 (majorantBody k) i (data x α β) ≐ add (multiply α (inst2 k i x)) β := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data x α β] (majorantBody k) ≐ _
  simp only [majorantBody, subst_inst2, subst_add, subst_multiply, subst_sndT, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let z := data x α β
  have hx : Γ ⊢[PRAAx] fstT z ≐ x := by ipra_pair_simp using [z, data]
  have hα : Γ ⊢[PRAAx] fstT (sndT z) ≐ α := by ipra_pair_simp using [z, data]
  have hβ : Γ ⊢[PRAAx] sndT (sndT z) ≐ β := by ipra_pair_simp using [z, data]
  exact RationalAlgebra.add_congr (RationalAlgebra.multiply_congr hα (congrInst2 k (.eqRefl i) hx)) hβ

private theorem embed_term (k : PTm 2) (i x : PTm n) :
    inst2 (embedBody k) i x = embed (inst2 k i x) := by simp only [embedBody, inst2, subst_embed]

private theorem majorant_sum (k : PTm 2) (N x α β : PTm n) :
    Γ ⊢[PRAAx] embed (RationalFiniteSum.sum (majorantBody k) N (data x α β)) ≐
      qadd (qmul (embed α) (sum (embedBody k) N x)) (natScale N (embed β)) := by
  let t := multiplyBody (embedBody k)
  let z := pairT (embed α) x
  let c := embed β
  have encoded := qsum_compile_add (Γ := Γ) t constantBody N z c
    (qsum_compile_mul_left (embed α) (embedBody k) N x (.eqRefl _)) (constant_sum c N).eqSymm
  refine (embed_sum (majorantBody k) N (data x α β)).eqTrans ((?_ : Γ ⊢[PRAAx]
    sum (embedBody (majorantBody k)) N (data x α β) ≐ _).eqTrans encoded.eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [z, c, Syn.shift, subst_data, subst_pairT, subst_embed]
  let sh (u : PTm n) := Syn.shift u
  rw [embed_term]
  let Δ : List (Fm PTm (n+1)) := lt (var 0) (sh N) :: Γ.map Fm.shift
  have read : Δ ⊢[PRAAx] embed (inst2 (majorantBody k) (var 0) (data (sh x) (sh α) (sh β))) ≐
      embed (add (multiply (sh α) (inst2 k (var 0) (sh x))) (sh β)) := by
    ipra_congr (embed (var 0) : PTm 1) with [majorant_at k (var 0) (sh x) (sh α) (sh β)] using [subst_embed]
  have left : Δ ⊢[PRAAx] inst2 (embedBody k) (var 0) (sh x) ≐ embed (inst2 k (var 0) (sh x)) := by
    rw [embed_term]; exact .eqRefl _
  have const : Δ ⊢[PRAAx] inst2 constantBody (var 0) (embed (sh β)) ≐ embed (sh β) := by
    simp only [constantBody, inst2, Syn.subst_var, Matrix.cons_val_one]
    exact .eqRefl _
  have right := qsum_read_add t constantBody (var 0) (pairT (embed (sh α)) (sh x)) (embed (sh β))
    (qsum_read_mul_left (embedBody k) (embed (sh α)) (var 0) (sh x) left) const
  exact read.eqTrans ((embed_add _ _).eqTrans ((qadd_congr (embed_multiply _ _) (.eqRefl _)).eqTrans right.eqSymm))

def average (f : PTm 2) (N x : PTm n) : PTm n := qmul (weight one one N) (sum f N x)

private theorem scaled_constant (q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] qmul (weight one one N) (natScale N q) ≐ q := by
  have hOne : Γ ⊢[PRAAx] weight one one one ≐ GaussianRationalReciprocal.qone :=
    (unit_weight one (le_refl one)).eqSymm.eqTrans RationalGaussianEmbedding.embed_one
  have eq : Γ ⊢[PRAAx] qmul (weight one one N) (naturalPoint N) ≐ GaussianRationalReciprocal.qone :=
    (qmul_congr (by ipra_congr (weight one one (var 0) : PTm 1) with [(Common.mul_one_right N).eqSymm]) (.eqRefl _)).eqTrans
      ((weight_repetition one one N one (le_refl one) hN (le_refl one)).eqTrans hOne)
  exact (qmul_congr (.eqRefl _) (natScale_as_product N q)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr eq (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right q hq))))

private theorem scale_swap (w a b : PTm n) : Γ ⊢[PRAAx] qmul w (qmul a b) ≐ qmul a (qmul w b) :=
  (qmul_associative w a b).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative w a) (.eqRefl _)).eqTrans (qmul_associative a w b))

private theorem fraction_bound (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] bounded (embed (fraction A B)) A B :=
  embed_bound_of_le _ _ _ (GaussianRationalL1.nonnegative_of_representation _ _ _ hB (fraction_represents A B hB)) hB
    (RationalArgmin.reflexive _)

/-- Summing a row majorant `α * kernel + β` and dividing by the number
of grid points gives `α * mass + β`. -/
theorem average_majorized_error (f k : PTm 2) (N x y A B C D E T : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hT : Γ ⊢[PRAAx] le one T)
    (mass : Γ ⊢[PRAAx] bounded (average (embedBody k) N x) E T)
    (rows : Γ ⊢[PRAAx] termsMajorized f (majorantBody k) N y (data x (fraction A B) (fraction C D))) :
    Γ ⊢[PRAAx] bounded (average f N y) ((A*E)*D + C*(B*T)) ((B*T)*D) := by
  let α := fraction A B
  let β := fraction C D
  let W := fraction one N
  let R := RationalFiniteSum.sum (majorantBody k) N (data x α β)
  have sign := GaussianRationalL1.nonnegative_of_representation (Γ := Γ) _ _ _ hN (fraction_represents one N hN)
  have maj := majorized_multiply (embed W) (sum f N y) W R (embed_majorized W sign)
    (sum_majorized f (majorantBody k) N y (data x α β) rows)
  have calcMass : Γ ⊢[PRAAx] embed (multiply W R) ≐ qadd (qmul (embed α) (average (embedBody k) N x)) (embed β) :=
    (embed_multiply W R).eqTrans
      ((qmul_congr (unit_weight N hN) (majorant_sum k N x α β)).eqTrans
        ((qmul_add _ _ _).eqTrans
          (qadd_congr (scale_swap _ _ _) (scaled_constant (embed β) N hN (embed_canonical β)))))
  have BT := positive_product (Γ := Γ) _ _ hB hT
  have product := bounded_product _ _ A B E T hB hT (fraction_bound A B hB) mass
  have BTD := positive_product (Γ := Γ) _ _ BT hD
  have upper := bounded_sum _ _ (A*E) (B*T) C D BT hD product (fraction_bound C D hD)
  exact bound_congr (qmul_congr (unit_weight N hN) (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (majorant_bound _ _ _ _ BTD maj (bound_congr calcMass.eqSymm (.eqRefl _) (.eqRefl _) upper))

#print axioms average_majorized_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerWeightedErrors
