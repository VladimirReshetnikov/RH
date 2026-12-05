import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalActiveEntry

/-! Explicit coefficient and weight bounds independent of the coarse
geometric denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (psi_le wt)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (LamB inst2_LamB)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two)
open PrimeRemainderRationalFold (terminalCost)
open PrimeRemainderVariableFiniteEuler (entryWeight)
open RetainedPrimePowerConvolution (log_weight_bound)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coefficient_at (data : SmoothingData) (x t : PTm n) :
    let d := scalarAt data.twist x
    let q := scalarAt data.modulus x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    let H := fact (scalarAt data.cutoff x)
    inst2 (arithmeticCoefficient data) t x = twistedResidue d q t*Lam wt t (pairT M F)*quo H t := by
  change Syn.subst ![t,x] (arithmeticCoefficient data) = _
  simp only [arithmeticCoefficient,twistedResidue,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

/-- Bound the two original signed terminal columns together, and the
exact original normalized coefficient, in terms of one integer cap. -/
theorem original_entry_caps (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x t C : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hC : Γ ⊢[PRAAx] le t C)
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*C))) (scalarAt data.horizon x)) :
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] bounded (radiusPoint (inst2 (arithmeticCoefficient data) t x) H) (num 8*C) one ⋏
      le (terminalCost grid horizon data (pairT t x)) ((num 8*C*succ C)*H) := by
  intro H
  let M := scalarAt data.mesh x
  let L := scalarAt data.horizon x
  let F := fact L
  let B := fact (scalarAt data.cutoff x)
  let d := scalarAt data.twist x
  let q := scalarAt data.modulus x
  let W := inst2 (arithmeticCoefficient data) t x
  let y := pairT t x
  have checkH : Γ ⊢[PRAAx] le one H := positive_product _ _ (factorial_positive _) (factorial_positive _)
  have before : Γ ⊢[PRAAx] lt t (succ C) := Order.lt_succ_of_le hC
  have member := term_le_sum (LamB wt) (x := pairT M F) before
  rw [inst2_LamB] at member
  have cap := le_trans member (psi_le (N := C) hM hL)
  have div : Γ ⊢[PRAAx] le (quo B t) B := Division.quo_le_self (Common.pos_of_one_le ht)
  have read : Γ ⊢[PRAAx] le W ((num 8*C)*H) := by
    change Γ ⊢[PRAAx] le (inst2 (arithmeticCoefficient data) t x) ((num 8*C)*H)
    rw [coefficient_at]
    exact le_congr (.eqRefl _) (by dsimp only [H,B,F,L]; ipra_ring)
      (Common.mul_le_mul (Common.mul_le_mul (twisted_residue_le_two d q t) cap) div)
  have normalized : Γ ⊢[PRAAx] bounded (radiusPoint W H) (num 8*C) one :=
    bounded_radius_mono _ _ _ _ _ checkH (le_refl one)
      (le_congr (Common.mul_one_right W).eqSymm (.eqRefl _) read) (radius_bounded W H checkH)
  have coefficient : Γ ⊢[PRAAx] inst2 (arithmeticCoefficient data) (fstT y) (sndT y) ≐ W :=
    congrInst2 _ (fst_pair t x) (snd_pair t x)
  have tail : Γ ⊢[PRAAx] terminalCost grid horizon data y ≐ W*succ t := by
    let h := PrimeRemainderRationalHinge.originalHinge grid horizon data
    have readArg : scalarAt h.primePower y = fstT y := by
      change scalarAt (fstT (var 0)) y = fstT y
      simp only [scalarAt,subst_fstT,Syn.subst_var]
    have arg : Γ ⊢[PRAAx] scalarAt h.primePower y ≐ t := readArg ▸ fst_pair t x
    have columns : Γ ⊢[PRAAx] terminalCost grid horizon data y ≐ W+W*t :=
      congrAdd coefficient (congrMul coefficient arg)
    exact columns.eqTrans (by ipra_ring)
  have tailCap := Common.mul_le_mul read (Order.succ_le_succ hC)
  exact .andI normalized (le_congr tail.eqSymm (by ipra_ring) tailCap)

/-- The actual switched Euler row weight is bounded by the same binary
length cap for every root clock and positive variable argument. -/
theorem observed_weight_cap (l K b m t C : PTm n) (hC : Γ ⊢[PRAAx] le t (unit C)) :
    Γ ⊢[PRAAx] bounded (entryWeight l K (b+m) b t) C one := by
  let W := ComplexQuarticVariation.weight K (b+m) b t
  have root : Γ ⊢[PRAAx] bounded W one one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K (b+m) b t))
      (ComplexQuarticVariation.weight_bound K (b+m) b t)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
    (bounded_product_one (log_weight_bound l t C hC) root)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryCaps
