import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelReference

/-! A comparison on the wide disk bounds the high-degree signed
table. Only the unit disk is needed to compare the analytic model
with the low-degree germ. The finite correction is added last. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialFit

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FootJoinAgreement (inner_trans)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourInitialSplit (table agree corrected initial)
open RHContourRealModelReference (continuedModel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPoint (P Q K rb f r0 Ru Rt c μ A e v : PTm n) : Fm PTm n :=
  let m := continuedModel K rb f r0 Ru Rt (qadd c (qmul μ v))
  distanceBounded (evaluate P v) m one (unit e) ⋏
    bounded m A one ⋏ (bounded v one one ⟶ distanceBounded m (evaluate Q v) one (unit e))

def fit (P Q K rb f r0 Ru Rt c μ A e : PTm n) : Fm PTm n :=
  .all (bounded (var 0) (num 64) one ⟶
    atPoint (Syn.shift P) (Syn.shift Q) (Syn.shift K) (Syn.shift rb) (Syn.shift f)
      (Syn.shift r0) (Syn.shift Ru) (Syn.shift Rt) (Syn.shift c) (Syn.shift μ)
      (Syn.shift A) (Syn.shift e) (var 0))

ipra_subst atPoint
ipra_subst fit [Syn.shift_subst,Syn.subst_shift]

theorem wide (P Q K rb f r0 Ru Rt c μ A e : PTm n)
    (h : Γ ⊢[PRAAx] fit P Q K rb f r0 Ru Rt c μ A e) :
    Γ ⊢[PRAAx] diskCap P (num 64) one (one+A) one := by
  unfold diskCap
  ipra_enter [hv]
  have row := h.allOpen.wk.impE hv
  have near := distance_radius_mono _ _ _ _ one one (unit_positive _) (le_refl _)
    (mul_le_mul_left one (unit_positive _)) row.andE₁
  exact norm_from_distance_same (le_refl _) near row.andE₂.andE₁

theorem inner (P Q K rb f r0 Ru Rt c μ A p : PTm n)
    (h : Γ ⊢[PRAAx] fit P Q K rb f r0 Ru Rt c μ A (succ p)) :
    Γ ⊢[PRAAx] innerAgreement P Q p := by
  unfold innerAgreement
  ipra_enter [hu] with [h]
  ipra_scope u sh Δ shifting [p]
  let v := qmul (radiusPoint one (num 8)) u
  have hv : Δ ⊢[PRAAx] bounded v one one := by
    unfold v
    ipra_bound_arith with [radius_bounded (Γ := Δ) one (num 8) (by ipra_pos)]
  have inside := bounded_radius_mono _ _ _ (num 64) one (le_refl _) (le_refl _) (by ipra_le!) hv
  ipra_specialize h at v as row with [inside] using [fit]
  have first := row.andE₁
  have last := row.andE₂.andE₂.impE hv
  ipra_metric_chain [first,last]
  change Δ ⊢[PRAAx] le ((one+one)*unit p') (one*unit (succ p'))
  ipra_rw [FootJoinAgreement.unit_succ]
  ipra_le!

theorem signed (g : Grid) (τ : PTm 2) (D d N x P K rb f r0 Ru Rt c μ A p : PTm n)
    (hd : Γ ⊢[PRAAx] le d D)
    (paid : Γ ⊢[PRAAx] le ((one+A)*two*unit (succ p)) (pw (num 64) (succ d)))
    (h : Γ ⊢[PRAAx] fit (table g τ D N x) P K rb f r0 Ru Rt c μ A (succ (succ p))) :
    Γ ⊢[PRAAx] innerAgreement (table g τ d N x) P p := by
  have cap := wide _ _ _ _ _ _ _ _ _ _ _ _ h
  exact inner_trans _ _ _ p (RHContourInitialTruncation.reduce g τ D d N x (one+A)
    (num 64) (succ p) hd (by ipra_le!) cap paid) (inner _ _ _ _ _ _ _ _ _ _ _ _ h)

theorem corrected_germ (g : Grid) (α τ : PTm 2) (M D d N x Q P K rb f r0 Ru Rt c μ A p : PTm n)
    (hM : Γ ⊢[PRAAx] le M N)
    (tail : Γ ⊢[PRAAx] agree α τ M N x)
    (addition : Γ ⊢[PRAAx] corrected g α τ M d x Q P)
    (hd : Γ ⊢[PRAAx] le d D)
    (paid : Γ ⊢[PRAAx] le ((one+A)*two*unit (succ p)) (pw (num 64) (succ d)))
    (h : Γ ⊢[PRAAx] fit (table g τ D N x) P K rb f r0 Ru Rt c μ A (succ (succ p))) :
    Γ ⊢[PRAAx] innerAgreement (table g α d N x) Q p :=
  initial g α τ M N d x Q P p hM tail addition
    (signed g τ D d N x P K rb f r0 Ru Rt c μ A p hd paid h)

#print axioms corrected_germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialFit
