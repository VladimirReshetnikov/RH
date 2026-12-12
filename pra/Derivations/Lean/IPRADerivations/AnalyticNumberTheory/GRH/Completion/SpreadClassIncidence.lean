import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassIntersection
import IPRADerivations.Core.SumLemmas

/-! A correlation row whose two restrictions both vary is bounded
by the number of indices on which the two zero positions agree.
Only those indices have to be marked. The same shifts are used at
every index of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qsub_congr)
open GaussianPositiveRealArithmetic (positive_congr positive_natural)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column rowBody subst_column)
open GaussianRationalPermutationSum (contract)
open PowerResidue (res)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_price (A D X : PTm n) (h : Γ ⊢[PRAAx] X ≐ qzero) :
    Γ ⊢[PRAAx] price A D X := by
  have e := (qmul_congr (.eqRefl (naturalPoint D)) h).eqTrans (qmul_zero_right _)
  refine positive_congr (Prf.eqTrans ?_ (qsub_congr (.eqRefl _) e.eqSymm)) (positive_natural A)
  unfold naturalPoint
  ipra_gauss_eq

def covered (Y s p : PTm 2) (g i G x y J d u e v m : PTm n) :=
  disjoint Y s p g i G x y J ⋎
  (twoPhases Y s p g i G x y J d u e v ⋏ ((res e J v ≐ res d J u) ⟶ le one m))

theorem covered_price (Y s p : PTm 2) (g i G x y J d u e v m : PTm n)
    (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] gcd d J ≐ one) (he : Γ ⊢[PRAAx] gcd e J ≐ one)
    (h : Γ ⊢[PRAAx] covered Y s p g i G x y J d u e v m) :
    Γ ⊢[PRAAx] price (J*(pred J*m)) (pred J*pred J)
      (column (shifts (rowBody (entry Y s)) p) i J (baseRow g G x y)) := by
  unfold covered at h
  ipra_cases h as [off,both] with [hJ,hd,he]
  · exact zero_price _ _ _ (off_intersection _ _ _ _ _ _ _ _ _ off)
  · refine on_intersection _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hd he ?_ both.andE₁
    exact .impI (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (both.andE₂.wk.impE Prf.hyp0)))

def units (m : PTm 2) : PTm 2 :=
  fstT (var 1)*(pred (fstT (var 1))*inst2 m (var 0) (sndT (var 1)))

theorem units_at (m : PTm 2) (J z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (units m) i (pairT J z) ≐ J*(pred J*inst2 m i z) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT J z] (units m) ≐ _
  simp only [units,PTm.subst_mul,PTm.subst_pred,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2]

theorem units_total (m : PTm 2) (N J z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (units m)) N (pairT J z) ≐ J*(pred J*ap2 (sumF m) N z) := by
  refine Prf.eqTrans (sum_scale_bounded (units m) m N (J*pred J) z (pairT J z) ?_) (mul_assoc _ _ _)
  ipra_enter [hi]
  exact (units_at _ _ _ _).eqTrans (mul_assoc _ _ _).eqSymm

theorem incidence (Y s p q u v m : PTm 2) (g N G x y J d e z : PTm n)
    (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] gcd d J ≐ one) (he : Γ ⊢[PRAAx] gcd e J ≐ one)
    (perms : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶
      contract p q (Syn.shift N) (pairT (var 0) (Syn.shift (baseRow g G x y)))))
    (lines : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      covered Y s p (Syn.shift g) (var 0) (Syn.shift G) (Syn.shift x) (Syn.shift y) (Syn.shift J)
        (Syn.shift d) (inst2 u (var 0) (Syn.shift z)) (Syn.shift e) (inst2 v (var 0) (Syn.shift z))
        (inst2 m (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] price (pred J*ap2 (sumF m) N z) (pred J*pred J)
      (sum (rowBody (entry Y s)) N (baseRow g G x y)) := by
  refine line_prices _ p q (units m) _ _ _ (pairT J z) _ _ (le_trans Common.one_le_two hJ)
    perms ?_ (le_congr (.eqRefl _) (units_total _ _ _ _) (le_refl _))
  ipra_enter [hi] with [hJ] using [subst_price,subst_baseRow,subst_column]
  ipra_rw [units_at _ _ _ _] using [subst_price]
  exact covered_price _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ (Gcd.shift_coprime hd).wk
    (Gcd.shift_coprime he).wk (lines.allOpen.wk.impE hi)

#print axioms incidence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
