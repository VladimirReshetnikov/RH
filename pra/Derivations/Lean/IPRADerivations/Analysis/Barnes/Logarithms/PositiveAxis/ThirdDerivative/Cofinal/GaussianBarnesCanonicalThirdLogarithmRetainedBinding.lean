import IPRADerivations.Analysis.Barnes.Logarithms.PositiveAxis.ThirdDerivative.Cofinal.GaussianBarnesCanonicalThirdLogarithmCofinal
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate

/-!
# The full cubic Barnes logarithm series and the original retained evaluator

The full positive-axis series equals the sum of the exact kept cubic rows
and the previously checked order-three retained logarithmic derivative
name. Both sides use the original rational row program and its factorial
normalization.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalThirdLogarithmRetainedBinding

open_ipra
open LeanProofs.IPRA.Common (mul_le_mul pos_of_one_le pw_two)
open GaussianBarnesCanonicalThirdLogarithmRows (center)
open GaussianBarnesCanonicalThirdLogarithmSeries (value)
open GaussianBarnesCanonicalLogSchedule (initial initial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "T" => GaussianBarnesCanonicalHigherDerivative.nameF
local notation "S" => GaussianBarnesCanonicalThirdLogarithmCofinal.nameF
local notation "Sdata" => GaussianBarnesCanonicalThirdLogarithmCofinal.data
local notation "disk" => GaussianBarnesCanonicalLogCofinal.source

def data (A B R : PTm n) : PTm n :=
  addData (value A B (initial R)) (GaussianBarnesCanonicalHigherDerivative.data (center A B) R B zero)

def nameF : PR 2 := addF constantF T

def suffixLength (p : PTm n) : PTm n :=
  GaussianBarnesCanonicalHigherCofinal.length (GaussianBarnesCanonicalHigherDerivative.clock p zero) zero

@[simp] theorem subst_data {m : ℕ} (σ : Fin n → PTm m) (A B R : PTm n) :
    Syn.subst σ (data A B R) = data (Syn.subst σ A) (Syn.subst σ B) (Syn.subst σ R) := by
  simp [data]

theorem split_at (p A B R : PTm n) : Γ ⊢[PRAAx]
    qadd (ap2 constantF p (value A B (initial R)))
      (ap2 T p (GaussianBarnesCanonicalHigherDerivative.data (center A B) R B zero)) ≐
      value A B (initial R+suffixLength p) := by
  let N := pred (initial R)
  have h : Γ ⊢[PRAAx] succ N ≐ initial R := (pos_of_one_le (initial_positive R)).eqSymm
  have tail : Γ ⊢[PRAAx] GaussianBarnesCanonicalThirdLogarithmTail.value A B N (suffixLength p) ≐
      GaussianBarnesCanonicalHigherDerivative.value (center A B) B (initial R) zero (suffixLength p) := by
    change Γ ⊢[PRAAx] GaussianBarnesCanonicalHigherDerivative.value (center A B) B (succ N) zero (suffixLength p) ≐
      GaussianBarnesCanonicalHigherDerivative.value (center A B) B (initial R) zero (suffixLength p)
    ipra_congr (GaussianBarnesCanonicalHigherDerivative.value (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _,.eqRefl _,h,.eqRefl _,.eqRefl _]
  exact (qadd_congr (constant_at _ _) (GaussianBarnesCanonicalHigherDerivative.sample_at p (center A B) R B zero)).eqTrans
    ((qadd_congr (GaussianRationalFiniteSum.sum_index_congr GaussianBarnesCanonicalHigherDerivative.body h (.eqRefl _)) tail).eqSymm.eqTrans
      ((GaussianBarnesCanonicalThirdLogarithmCauchy.split A B N (suffixLength p)).eqSymm.eqTrans
        (GaussianRationalFiniteSum.sum_index_congr GaussianBarnesCanonicalHigherDerivative.body (congrAdd h (.eqRefl _)) (.eqRefl _))))

theorem length_lower (p : PTm n) : Γ ⊢[PRAAx] le (GaussianBarnesCanonicalThirdLogarithmCofinal.cutoff p)
    (suffixLength p) :=
  let g : PTm n := GaussianBarnesCanonicalThirdLogarithmCauchy.gain
  mul_le_mul (le_congr (by ipra_ring : Γ ⊢[PRAAx] g*one ≐ g)
    ((pw_succ two two).eqTrans (congrMul (pw_two two) (.eqRefl _))).eqSymm
    (mul_le_mul (le_refl g) (le_succ_self one))) (GaussianExponentialReference.unit_monotone (le_add_right _ _))

theorem diagonal_at (p A B R : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] disk (center A B) R B) : Γ ⊢[PRAAx]
    distanceBounded (ap2 S p (Sdata A B)) (ap2 nameF p (data A B R)) (num 4) (unit p) := by
  let N := pred (initial R)
  let L := suffixLength p
  have ct : Γ ⊢[PRAAx] value A B (succ (N+L)) ≐ value A B (initial R+L) :=
    GaussianRationalFiniteSum.sum_index_congr GaussianBarnesCanonicalHigherDerivative.body
      ((by ipra_ring : Γ ⊢[PRAAx] succ (N+L) ≐ succ N+L).eqTrans
        (congrAdd (pos_of_one_le (initial_positive R)).eqSymm (.eqRefl _))) (.eqRefl _)
  have left := distance_symmetric _ _ _ _ (unit_positive p)
    (distance_congr ct (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (GaussianBarnesCanonicalThirdLogarithmCofinal.late_prefix_error p A B (N+L)
        (.andI hA h.andE₁) (le_trans (length_lower p) (le_add_left L N))))
  have right : Γ ⊢[PRAAx] distanceBounded (value A B (initial R+L)) (ap2 nameF p (data A B R)) (num 3) (unit p) :=
    distance_symmetric _ _ _ _ (unit_positive p)
      (distance_congr (.eqRefl _) (split_at p A B R) (by unfold GaussianNameRingLaws.three; ipra_ring) (.eqRefl _)
        (GaussianNameRingLaws.add_sample_error constantF T (value A B (initial R))
          (GaussianBarnesCanonicalHigherDerivative.data (center A B) R B zero) p
          (constant_regular _) (GaussianBarnesCanonicalHigherDerivative.regular (center A B) R B zero h)))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) left right)

theorem binding (A B R : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] disk (center A B) R B) :
    Γ ⊢[PRAAx] crossEquivalent S nameF (Sdata A B) (data A B R) := by
  apply cross_of_diagonal_rate S nameF (Sdata A B) (data A B R) (num 4)
    (GaussianBarnesCanonicalThirdLogarithmCofinal.regular _ _ (.andI hA h.andE₁))
    (add_fast _ _ _ _ (constant_regular _) (GaussianBarnesCanonicalHigherDerivative.regular _ _ _ _ h))
  ipra_enter with [ha := hA, hd := h] using [one, GaussianBarnesCanonicalLogCofinal.subst_source,
    GaussianBarnesCanonicalThirdLogarithmRows.subst_center]
  simpa only [diagonalRate,Syn.shift,subst_data,GaussianBarnesCanonicalThirdLogarithmCofinal.subst_data,
    LeanProofs.IPRA.PTm.subst_num] using diagonal_at (var 0) (Syn.shift A) (Syn.shift B) (Syn.shift R) ha hd

theorem actual_Barnes_cubic_logarithm_retained_binding_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (let A := var 0
       let B := var 1
       let R := var 2
       (le one A ⋏ disk (center A B) R B) ⟶ crossEquivalent S nameF (Sdata A B) (data A B R)) :=
  closeUniv 3 (.impI (binding _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalThirdLogarithmRetainedBinding
