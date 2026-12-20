import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRootSumBounds

/-! Moving the prime transform from a rounded vertex to a disk
point requires no variation bound for the barrier or the coefficient
κ. These terms cancel in the difference with the model. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialVariation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open FarRightValue (transformValue windowSide reference_value_far)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qsub distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone reciprocal bound_congr bounded_product_one_left)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRootSumBounds (inverse translate change magnitude)
open TubeMarksNodes (factorsApart subst_factorsApart)
open WeightedContourNode (chartModel)
open WeightedContourTables (chartPoint chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def apart (Ru Rt r0 z F : PTm n) : Fm PTm n :=
  factorsApart Ru z one F ⋏ factorsApart Rt z one F ⋏
    lower (chartPoint r0 z) one F ⋏ lower (qsub (chartPoint r0 z) qone) one F

def numerator (Ru Rt r0 z : PTm n) :=
  qadd (qsub (rootSum Rt (length Rt) z) (rootSum Ru (length Ru) z))
    (reciprocal (qsub (chartPoint r0 z) qone))

def transform (Ru Rt r0 f z : PTm n) :=
  transformValue f (chartPoint r0 z) (numerator Ru Rt r0 z)

def size (Ru Rt F : PTm n) := length Rt*F+length Ru*F+F

def rate (Ru Rt F : PTm n) :=
  let u := F*(F*two)
  F*F*size Ru Rt u + (F*u+u*F)*size Ru Rt F

ipra_subst apart [subst_factorsApart]
ipra_subst numerator [subst_length]
ipra_subst transform
ipra_subst size [subst_length]
ipra_subst rate

private theorem product (a b x y A C U V B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] bounded a A one) (hy : Γ ⊢[PRAAx] bounded y C one)
    (hb : Γ ⊢[PRAAx] distanceBounded b y U B)
    (hx : Γ ⊢[PRAAx] distanceBounded a x V B) :
    Γ ⊢[PRAAx] distanceBounded (qmul a b) (qmul x y) (A*U+V*C) B :=
  distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (by ipra_ring) (.eqRefl _)
    (GaussianNameArithmetic.product_distance b y a x U V B A C hB hb hx ha hy)

theorem variation (Ru Rt r0 f x y F B : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hx : Γ ⊢[PRAAx] apart Ru Rt r0 x F) (hy : Γ ⊢[PRAAx] apart Ru Rt r0 y F)
    (near : Γ ⊢[PRAAx] distanceBounded x y two B) :
    Γ ⊢[PRAAx] distanceBounded (transform Ru Rt r0 f x) (transform Ru Rt r0 f y)
      (rate Ru Rt F) B := by
  unfold apart at hx hy
  ipra_rcases hx as ⟨xu,xt,x₀,x₁⟩
  ipra_rcases hy as ⟨yu,yt,y₀,y₁⟩
  have h₀ := translate _ _ r0 _ _ near
  have h₁ := translate _ _ qone _ _ h₀
  have i₀ := inverse _ _ _ _ _ hF hB x₀ y₀ h₀
  have i₁ := inverse _ _ _ _ _ hF hB x₁ y₁ h₁
  have bx₀ := inverse_bound _ _ _ (le_refl _) hF x₀
  have bx₁ := inverse_bound _ _ _ (le_refl _) hF x₁
  have by₁ := inverse_bound _ _ _ (le_refl _) hF y₁
  have atom := product _ _ _ _ _ _ _ _ _ hB bx₀ by₁ i₁ i₀
  have delta := distance_difference_same _ _ _ _ _ _ _ hB
    (change Rt _ _ _ _ _ hF hB xt yt near) (change Ru _ _ _ _ _ hF hB xu yu near)
  have top := sum_distance _ _ _ _ _ _ _ hB delta i₁
  have cap : Γ ⊢[PRAAx] bounded (numerator Ru Rt r0 y) (size Ru Rt F) one := by
    unfold numerator size
    ipra_bound_arith with [magnitude Ru y F hF yu,magnitude Rt y F hF yt]
  exact multiply_distance_bound _ _ _ _ _ hB hf
    (product _ _ _ _ _ _ _ _ _ hB (bounded_product_one_left (le_refl _) bx₀ bx₁) cap top atom)

theorem read (K rb κ f r0 Ru Rt z F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hz : Γ ⊢[PRAAx] apart Ru Rt r0 z F) :
    Γ ⊢[PRAAx] chartModel K rb κ f r0 Ru Rt z ≐
      windowSide K (chartPole r0 rb) κ f (chartPoint r0 z) (transform Ru Rt r0 f z) :=
  reference_value_far _ _ _ _ _ _ _
    (reciprocal_identity_of_lower _ _ _ (le_refl _) hF hz.andE₂.andE₂.andE₁)
    (reciprocal_identity_of_lower _ _ _ (le_refl _) hF hz.andE₂.andE₂.andE₂)

private theorem move (a b Q X Y A m : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded (qsub b Y) (qsub b Q) A (unit m))
    (change : Γ ⊢[PRAAx] distanceBounded Y X one (unit m)) :
    Γ ⊢[PRAAx] distanceBounded (qsub a Q) (qsub a X) (A+one) (unit m) := by
  have link : Γ ⊢[PRAAx] distanceBounded Q Y A (unit m) :=
    bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) h
  exact bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (unit_positive m)
      (distance_triangle_same _ _ _ _ _ _ (unit_positive m) link change))

theorem transfer (K rb κ f r0 Ru Rt x y F B Q A m : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hx : Γ ⊢[PRAAx] apart Ru Rt r0 x F) (hy : Γ ⊢[PRAAx] apart Ru Rt r0 y F)
    (near : Γ ⊢[PRAAx] distanceBounded x y two B)
    (paid : Γ ⊢[PRAAx] le (rate Ru Rt F*unit m) B)
    (rounded : Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt y)
      (windowSide K (chartPole r0 rb) κ f (chartPoint r0 y) Q) A (unit m)) :
    Γ ⊢[PRAAx] distanceBounded (windowSide K (chartPole r0 rb) κ f (chartPoint r0 x) Q)
      (chartModel K rb κ f r0 Ru Rt x) (A+one) (unit m) := by
  have raw := variation Ru Rt r0 f y x F B hF hB hf hy hx (distance_symmetric _ _ _ _ hB near)
  have shift := distance_radius_mono _ _ _ _ one _ hB (unit_positive m)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) raw
  have atY := distance_congr (read _ _ _ _ _ _ _ _ _ hF hy) (.eqRefl _) (.eqRefl _) (.eqRefl _) rounded
  exact distance_congr (.eqRefl _) (read _ _ _ _ _ _ _ _ _ hF hx).eqSymm (.eqRefl _) (.eqRefl _)
    (move _ _ _ _ _ _ _ atY shift)

#print axioms variation
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialVariation
