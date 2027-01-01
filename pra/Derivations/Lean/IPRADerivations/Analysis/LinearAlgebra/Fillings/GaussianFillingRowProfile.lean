import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupSize
import IPRADerivations.Combinatorics.OccupancyDegree

/-! # Reading factorials and degrees from the rows of each group

The i-th row of a group counts exactly its columns of height greater
than i. A formula for these counts gives both the factorial product
and the degree used by the filling operator estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (initial initial_lt_bit initial_total)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (mass subst_mass cell_at)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_zero_of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingOccupancy (groupHeight groupHeight_at)
open Products (fact)
open SpreadColumnBasis.Short (heights subst_heights)
open TerminalFillingProductAction (height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N y j i x : PTm n} {g f : PTm 2}

def rowBit : PTm 2 := ltBit (fstT (var 1)) (height (entry (sndT (var 1)) (var 0)))

theorem rowBit_at (k i D : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBit k (pairT i D) ≐ ltBit i (height (entry D k)) := by
  ipra_eval! [rowBit,subst_ltBit,subst_height,subst_entry]

def groupRow (g : PTm 2) (D d y j i : PTm n) := mass g rowBit d j y (pairT i D)

ipra_subst groupRow

private theorem masked_bit (u j i h : PTm n) :
    Γ ⊢[PRAAx] ltBit i (eqb u j * h) ≐ eqb u j * ltBit i h := by
  ipra_rcases eq_or_ne u j as e | e
  · ipra_rw [eqb_of_eq e,one_mul,one_mul] using [subst_ltBit]
  · ipra_rw [eqb_of_ne e,zero_mul,zero_mul] using [subst_ltBit]
    exact lt_bit_zero_of_le (zero_le i)

theorem groupRow_at (g : PTm 2) (D d y j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (initial (groupHeight g))) i (pairT d (pairT j (pairT D y))) ≐
      groupRow g D d y j i := by
  refine (oB_at _ _ _ _).eqTrans ?_
  unfold groupRow mass
  apply sum_congr_bounded
  ipra_enter [_hk]
  ipra_rw [Fubini.row_pt,initial_lt_bit,groupHeight_at,masked_bit,
    cell_at,rowBit_at] using [subst_ltBit]

def rowProfile (g : PTm 2) (D d N y j : PTm n) (f : PTm 2) (x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶
    groupRow g (Syn.shift D) (Syn.shift d) (Syn.shift y) (Syn.shift j) (var 0) ≐
      inst2 f (var 0) (Syn.shift x))

ipra_subst rowProfile

theorem rowProfile_at (p : Γ ⊢[PRAAx] rowProfile g D d N y j f x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 (oB (initial (groupHeight g))) i (pairT d (pairT j (pairT D y))) ≐ inst2 f i x := by
  refine (groupRow_at _ _ _ _ _ _).eqTrans ?_
  ipra_elim p at i with [hi] using [rowProfile,subst_groupRow,subst_inst2]

theorem groupFactorial_of_profile (p : Γ ⊢[PRAAx] rowProfile g D d N y j f x) :
    Γ ⊢[PRAAx] groupFactorial g D d N y j ≐ ap2 (prodF (fact f)) N x := by
  unfold groupFactorial
  apply prod_congr_bounded
  ipra_enter [hi] with [p] using [subst_rowProfile]
  simp only [inst2,factorials,fact,subst_ap2,PTm.subst_zero]
  exact congrAp2 factF (rowProfile_at p hi) (.eqRefl _)

theorem groupSize_of_profile (hN : Γ ⊢[PRAAx] heights D d N)
    (p : Γ ⊢[PRAAx] rowProfile g D d N y j f x) :
    Γ ⊢[PRAAx] groupSize g D d y j ≐ ap2 (sumF f) N x := by
  refine (initial_total (groupHeight g) N d (pairT j (pairT D y)) ?_).eqSymm.eqTrans
    (sum_congr_bounded _ _ _ _ _ ?_)
  · ipra_enter [hk] with [hN] using [subst_heights]
    exact le_congr (groupHeight_at _ _ _ _ _).eqSymm (.eqRefl _)
      (le_trans (le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (Common.eqb_le_one _ _)))
        (height_le hN hk))
  · ipra_enter [hi] with [p] using [subst_rowProfile]
    exact rowProfile_at p hi

theorem group_from_profile (hN : Γ ⊢[PRAAx] heights D d N)
    (p : Γ ⊢[PRAAx] rowProfile g D d N y j f x) :
    Γ ⊢[PRAAx] groupFactorial g D d N y j ≐ ap2 (prodF (fact f)) N x ⋏
      groupSize g D d y j ≐ ap2 (sumF f) N x :=
  .andI (groupFactorial_of_profile p) (groupSize_of_profile hN p)

#print axioms rowBit_at
#print axioms subst_groupRow
#print axioms groupRow_at
#print axioms subst_rowProfile
#print axioms rowProfile_at
#print axioms groupFactorial_of_profile
#print axioms groupSize_of_profile
#print axioms group_from_profile

end LeanProofs.IPRA.Analysis.GaussianFillingAction
