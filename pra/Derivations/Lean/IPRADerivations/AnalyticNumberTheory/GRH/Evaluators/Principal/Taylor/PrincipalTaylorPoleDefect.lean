import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightedExponentialTail
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalRowSpanPivotTransfer
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The actual harmonic Taylor pole correction has a telescoping
adjacent error bound at the original fractional report radius. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleDefect

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianRationalHorner (canonical qadd qmul qzero)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative qmul_associative qmul_one_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qmul_zero_right)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalRowElimination (distribute_right)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianScalarExponentialDiagonal (coefficient coefficient_canonical)
open PrincipalTaylorHarmonicIncrement (input jump signPoint literal_increment_split weighted_quadratic_drop_at)
open PrincipalTaylorIncrementDiagonal (highPart)
open PrincipalTaylorPoleLinear (weightedCoefficient coefficient_gain_at gain_paid_by_drop_at harmonic_linear_error)
open PrincipalTaylorBoundaryWeight (bareBoundary boundary_weight_error)
open NonprincipalOuterLogIncrement (increment)
open NonprincipalOuterGainDrop (dropNumerator dropDenominator numeratorAt denominatorAt
  denominator_positive_at dropNumeratorAt dropDenominatorAt drop_den_positive_at)
open NonprincipalTaylorWideWeight (radiusNumerator radiusNumeratorAt)
open NonprincipalOuterGainDyadicRate (blockWidth)
open GammaEulerConstantName (mesh mesh_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boundary (p A z N j : PTm n) : PTm n := qmul (bareBoundary A N) (coefficient (input p z N) j)

def slope (p a z N j : PTm n) : PTm n :=
  let A := succ (succ a)
  qadd (qmul (radiusPoint (succ a) one) (weightedCoefficient p A z N (succ j)))
    (qmul z (weightedCoefficient p A z N j))

def defect (p a z N j : PTm n) : PTm n :=
  let A := succ (succ a)
  qsub (qadd (boundary p A z (succ N) (succ j)) (slope p a z N j))
    (boundary p A z N (succ j))

private theorem coefficient_raw_at (f : ℕ) (p a z N j : PTm n) (hf : Γ ⊢[PRAAx] le one (num f)) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f a) (succ (num f)))
    (hN : Γ ⊢[PRAAx] le one N) :
    let Q := mesh p
    Γ ⊢[PRAAx] bounded (coefficient (input p z N) j)
      (pw N (succ a)*numeratorAt f Q N) (denominatorAt f Q N) := by
  let Q := mesh p
  let D := denominatorAt f Q N
  let E := pw N (succ a)
  let x := coefficient (input p z N) j
  let t := radiusPoint E one
  have he : Γ ⊢[PRAAx] le one E := pw_one_le hN _
  have hd : Γ ⊢[PRAAx] le one D := denominator_positive_at f Q N
  have inv := GaussianRationalTravelScaling.inverse_radius E one he (le_refl _)
  have back : Γ ⊢[PRAAx] qmul t (weightedCoefficient p (succ a) z N j) ≐ x :=
    (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr ((qmul_commutative _ _).eqTrans inv) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (coefficient_canonical _ _))))
  ipra_bound_congr (bounded_product _ _ _ _ _ _ (le_refl one) hd (radius_bounded E one (le_refl one))
    (coefficient_gain_at f p a z N j hf hc hz hN)) with [back]

private theorem one_drop_at (f : ℕ) (p a z N j X C : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f))
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f a) (succ (num f)))
    (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] bounded X C (succ N*pw N (succ a))) :
    let Q := mesh p
    Γ ⊢[PRAAx] bounded (qmul X (coefficient (input p z N) j))
      (blockWidth f*C*dropNumeratorAt f Q N) (dropDenominatorAt f Q N) := by
  let Q := mesh p
  let E := pw N (succ a)
  let R := qmul X (coefficient (input p z N) j)
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le hN _
  have close : Γ ⊢[PRAAx] bounded R (C*numeratorAt f Q N) (succ N*denominatorAt f Q N) := by
    ipra_radius_mono (bounded_product _ _ _ _ _ _ (by ipra_pos [hE]) (denominator_positive_at f Q N) hX
      (coefficient_raw_at f p a z N j hf hc hz hN)) with [hE, denominator_positive_at (Γ := Γ) f Q N]
  exact gain_paid_by_drop_at f Q N C R (mesh_positive p) hN close

private theorem bare_slope (N a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (radiusPoint a one) (radiusPoint one (pw N (succ a))) ≐
      radiusPoint a (pw N (succ a)) :=
  (radius_multiply a one one (pw N (succ a)) (le_refl _) (pw_one_le hN _)).eqTrans
    (radius_congr (Common.mul_one_right _) (one_mul _))

private theorem rearrange_tail (a b c d e : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qadd a b) c) (qadd d e) ≐ qadd (qadd (qadd a d) (qadd b e)) c :=
  (qadd_associative _ _ _).eqTrans ((qadd_congr (.eqRefl _) (qadd_commutative _ _)).eqTrans
    ((qadd_associative _ _ _).eqSymm.eqTrans (qadd_congr (GaussianRationalFiniteSum.add_shuffle a b d e) (.eqRefl _))))

private theorem exact_defect (p a z N j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let A := succ (succ a)
    let Y := succ N
    let m := succ a
    let C := coefficient (input p z N) (succ j)
    let D := coefficient (input p z N) j
    let F := radiusPoint one (pw N A)
    let L := qmul (bareBoundary A Y) (increment N (mesh p))
    let R := qsub (qadd (bareBoundary A Y) (radiusPoint m (pw N A))) (bareBoundary A N)
    let H := highPart (jump p z N) (input p z N) j
    Γ ⊢[PRAAx] defect p a z N j ≐ qadd (qadd (qmul R C) (qmul (qsub F L) (qmul z D)))
      (qmul (bareBoundary A Y) H) := by
  intro A Y m C D
  let b := bareBoundary A Y
  let f := radiusPoint one (pw N A)
  let v := bareBoundary A N
  let l := increment N (mesh p)
  let h := jump p z N
  let T := qmul z D
  let F := radiusPoint m (pw N A)
  let L := qmul b l
  let H := highPart h (input p z N) j
  let w := qmul b H
  have sign : Γ ⊢[PRAAx] signPoint ≐ (GaussianRationalMatrixFiniteSums.minusOne : PTm n) :=
    (PrincipalWeightedExponentialTail.minus_one_code (Γ := Γ)).eqSymm
  have jumpRead : Γ ⊢[PRAAx] h ≐ qmul (qnegative z) l :=
    (qmul_congr (qmul_congr sign (.eqRefl _)) (.eqRefl _)).eqTrans
      ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
        ((qmul_associative _ _ _).eqSymm.eqTrans
          (qmul_congr (GaussianRationalMatrixFiniteSums.negative_as_minusOne z).eqSymm (.eqRefl _)))))
  have term : Γ ⊢[PRAAx] qmul b (qmul h D) ≐ qmul (qnegative T) L := by
    have e : Γ ⊢[PRAAx] qmul b (qmul (qmul (qnegative z) l) D) ≐ qmul (qmul (qnegative z) D) (qmul b l) :=
      (qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_shuffle (qnegative z) l D b).eqTrans
          (qmul_congr (.eqRefl _) (qmul_commutative _ _))))
    exact (qmul_congr (.eqRefl _) (qmul_congr jumpRead (.eqRefl _))).eqTrans
      (e.eqTrans (qmul_congr (GaussianInverseBinomialRows.negative_product z D).eqSymm (.eqRefl _)))
  have expand : Γ ⊢[PRAAx] boundary p A z Y (succ j) ≐
      qadd (qadd (qmul b C) (qmul (qnegative T) L)) w :=
    (qmul_congr (.eqRefl _) (literal_increment_split p z N j hN)).eqTrans
      ((qmul_add _ _ _).eqTrans (qadd_congr ((qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) term)) (.eqRefl _)))
  have linear : Γ ⊢[PRAAx] slope p a z N j ≐ qadd (qmul F C) (qmul f T) :=
    qadd_congr ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (bare_slope N m hN) (.eqRefl _)))
      ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
        (qmul_associative _ _ _)))
  let a₀ := qmul b C
  let a₁ := qmul F C
  let a₂ := qmul (qnegative T) L
  let a₃ := qmul f T
  have gather : Γ ⊢[PRAAx] qadd (qadd a₀ a₁) (qadd a₂ a₃) ≐
      qadd (qmul (qadd b F) C) (qmul (qsub f L) T) :=
    (qadd_associative _ _ _).eqSymm.eqTrans
      ((GaussianRationalRowSpanPivotTransfer.collect_correction (qadd a₀ a₁) f L T).eqTrans
        (qadd_congr (distribute_right b F C).eqSymm (.eqRefl _)))
  have combine : Γ ⊢[PRAAx] qadd (boundary p A z Y (succ j)) (slope p a z N j) ≐
      qadd (qadd (qmul (qadd b F) C) (qmul (qsub f L) T)) w :=
    (qadd_congr expand linear).eqTrans ((rearrange_tail _ _ _ _ _).eqTrans (qadd_congr gather (.eqRefl _)))
  let G := qmul (qadd b F) C
  let E := qmul (qsub f L) T
  let V := qmul v C
  have front : Γ ⊢[PRAAx] qsub G V ≐ qmul (qsub (qadd b F) v) C :=
    (qsub_congr (qmul_commutative _ _) (qmul_commutative _ _)).eqTrans
      ((multiplication_difference C (qadd b F) v).eqTrans (qmul_commutative _ _))
  have reorder : Γ ⊢[PRAAx] qsub (qadd (qadd G E) w) V ≐ qadd (qadd (qsub G V) E) w :=
    (qadd_swap_tail (qadd G E) w (qnegative V)).eqTrans
      (qadd_congr (qadd_swap_tail G E (qnegative V)) (.eqRefl _))
  exact (qsub_congr combine (.eqRefl _)).eqTrans
    (reorder.eqTrans (qadd_congr (qadd_congr front (.eqRefl _)) (.eqRefl _)))

private theorem high_part_congr (x y : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] highPart x y i ≐ highPart x y j := by
  have h : Γ ⊢[PRAAx] succ i ≐ succ j := by
    ipra_congr (succ (var 0) : PTm 1) with [e]
  exact GaussianRationalFiniteSum.sum_index_congr (offB GaussianScalarExponentialDiagonal.termBody) e
    (congrPairT (.eqRefl two) (congrPairT (.eqRefl x) (congrPairT (.eqRefl y) h)))

private theorem quadratic_any_at (f : ℕ) (p a z N j : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f))
    (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f a) (succ (num f))) :
    let Q := mesh p
    let V := succ a
    Γ ⊢[PRAAx] bounded (qmul (bareBoundary V (succ N)) (highPart (jump p z N) (input p z N) j))
      ((two*blockWidth f)*V*V*dropNumeratorAt f Q N) (dropDenominatorAt f Q N) := by
  intro Q V
  let h := jump p z N
  let x := input p z N
  let b := bareBoundary V (succ N)
  refine (zero_or_succ j).orE ?_ ?_
  · let Δ := (j ≐ zero) :: Γ
    have read : Δ ⊢[PRAAx] qmul b (highPart h x j) ≐ qzero :=
      (qmul_congr (.eqRefl b) ((high_part_congr h x Prf.hyp0).eqTrans
        (GaussianRationalFiniteSum.sum_zero _ _))).eqTrans (qmul_zero_right b)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianMonicResidualRadius.zero_bounded _ _ (drop_den_positive_at f Q N))
  · ipra_bound_congr (weighted_quadratic_drop_at f p z N a (pred j) hf.wk hN.wk hz.wk)
      with [high_part_congr h x Prf.hyp0]

/-- Every genuine positive-degree pole-correction row has a uniform
finite bound by a single positive drop from the same harmonic mesh. -/
theorem defect_drop_at (f : ℕ) (p a z N j : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f))
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ a)) (succ (num f))) :
    let Q := mesh p
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded (defect p a z N j)
      ((num 4*blockWidth f)*A*A*dropNumeratorAt f Q N) (dropDenominatorAt f Q N) := by
  intro Q A
  let m := succ a
  let Y := succ N
  let b := bareBoundary A Y
  let inv := radiusPoint one (pw N A)
  let F := radiusPoint m (pw N A)
  let L := qmul b (increment N Q)
  let R := qsub (qadd b F) (bareBoundary A N)
  let C := coefficient (input p z N) (succ j)
  let D := coefficient (input p z N) j
  let H := highPart (jump p z N) (input p z N) j
  let G := dropNumeratorAt f Q N
  let K := dropDenominatorAt f Q N
  have hE := pw_one_le hN A
  have hzA : Γ ⊢[PRAAx] bounded z A one := by ipra_radius_mono hz using [radiusNumeratorAt]
  have e₁ : Γ ⊢[PRAAx] bounded (qmul R C) (blockWidth f*(m*m)*G) K :=
    one_drop_at f p m z N (succ j) R (m*m) hf hc hz hN (boundary_weight_error N a hN)
  have h₂ : Γ ⊢[PRAAx] bounded (qmul (qsub inv L) z) (A*A) (Y*pw N A) :=
    bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
      (bounded_product _ _ _ _ _ _ (by ipra_pos [hE]) (le_refl one)
        (harmonic_linear_error N Q a hN (mesh_positive p)) hzA)
  have e₂ : Γ ⊢[PRAAx] bounded (qmul (qsub inv L) (qmul z D)) (blockWidth f*(A*A)*G) K := by
    ipra_bound_congr (one_drop_at f p m z N j (qmul (qsub inv L) z) (A*A) hf hc hz hN h₂)
      with [qmul_associative (qsub inv L) z D]
  have e₃ : Γ ⊢[PRAAx] bounded (qmul b H) ((two*blockWidth f)*A*A*G) K := quadratic_any_at f p m z N j hf hN hz
  ipra_bound_arith with [exact_defect p a z N j hN, e₁, e₂, e₃, drop_den_positive_at (Γ := Γ) f Q N] using [A, m]

theorem defect_drop (p a z N j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator (succ a)) (num 128)) :
    let Q := mesh p
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded (defect p a z N j)
      (num 1028*A*A*dropNumerator Q N) (dropDenominator Q N) := by
  intro Q A
  have factor : Γ ⊢[PRAAx] num 4*blockWidth 127 ≐ (num 1028 : PTm n) := by
    change Γ ⊢[PRAAx] num 4*succ (two*succ (num 127)) ≐ num 1028
    ipra_ring
  exact bound_congr (.eqRefl _) (congrMul (congrMul (congrMul factor (.eqRefl A)) (.eqRefl A))
    (.eqRefl (dropNumerator Q N))) (.eqRefl _)
    (defect_drop_at 127 p a z N j (by ipra_pos) hN hc hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleDefect
