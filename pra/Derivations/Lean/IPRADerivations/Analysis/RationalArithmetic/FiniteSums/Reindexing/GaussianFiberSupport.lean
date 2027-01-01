import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeneratedSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm

/-! # A nonzero sum with values constant on each fiber

If the sum of the products of values and weights is nonzero, the
weights alone have nonzero sum on some fiber. Only the labels and
the products need fixed term programs. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianGeneratedSum

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff mem_or_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalFubini (row rowBody row_sum_at row_entry column column_body_at column_entry
  columnSumBody column_sum_at rowFirst)
open GaussianRationalHorner (qzero subst_qzero qmul qmul_canonical canonical canonical_congr)
open GaussianRationalNonzeroSummand (first_nonzero_of_sum)
open GaussianRationalSingleTerm (othersZero sum_single)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open RationalArithmetic (select subst_select select_zero select_one)

variable {M : PRAModel} {z : M.V} {f F : PTm 2} {N K x y : PTm 1}

theorem nonzero_summand (nz : neg (sum f N x ≐ qzero) ∈ theory M z) :
    ∃ i, lt i N ∈ theory M z ∧ neg (inst2 f i x ≐ qzero) ∈ theory M z :=
  ⟨_,mem_and_iff.mp (ipra_fact [nz] => first_nonzero_of_sum _ _ _ nz)⟩

private def pieces (F f : PTm 2) : PTm 3 :=
  select (eqb (inst2 F (var 1) (sndT (var 2))) (var 0)) qzero (inst2 f (var 1) (fstT (var 2)))

private theorem piece_at {n : ℕ} {Γ : List (Fm PTm n)} (F f : PTm 2) (a i x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (pieces F f) a i (pairT x y) ≐
      select (eqb (inst2 F i y) a) qzero (inst2 f i x) := by
  ipra_eval! [pieces,subst_select,subst_eqb,subst_qzero,subst_inst2]

private theorem column_at {n : ℕ} {Γ : List (Fm PTm n)} {i K x y : PTm n}
    (hi : Γ ⊢[PRAAx] lt (inst2 F i y) K) (can : Γ ⊢[PRAAx] canonical (inst2 f i x)) :
    Γ ⊢[PRAAx] column (pieces F f) i K (pairT x y) ≐ inst2 f i x := by
  have e := (column_entry (Γ := Γ) (pieces F f) (inst2 F i y) i (pairT x y)).eqTrans
    ((piece_at _ _ _ _ _ _).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _))))
  refine (sum_single _ _ _ _ hi ?_ (canonical_congr e can)).eqTrans e
  unfold othersZero
  ipra_enter [_ha,ne] using [neg,subst_pairT,subst_inst2,subst_qzero]
  rw [← column_body_at]
  exact (column_entry _ _ _ _).eqTrans ((piece_at _ _ _ _ _ _).eqTrans
    (select_zero _ _ _ (eqb_of_ne (Order.ne_symm ne))))

private theorem split (gen : Generated M z)
    (range : ∀ i, lt i N ∈ theory M z → lt (inst2 F i y) K ∈ theory M z)
    (can : ∀ i, lt i N ∈ theory M z → canonical (inst2 f i x) ∈ theory M z) :
    (rowFirst (pieces F f) K N (pairT x y) ≐ sum f N x) ∈ theory M z := by
  have e : termsEqual (columnSumBody (pieces F f)) f N
      (pairT K (pairT x y)) x ∈ theory M z := by
    unfold termsEqual
    ipra_model_enter gen [i,hi] using [Fm.subst_eq,subst_inst2,subst_pairT]
    ipra_derive [h := range i hi,c := can i hi]
    exact (column_sum_at _ _ _ _).eqTrans (column_at h c)
  ipra_derive [e]
  exact (GaussianRationalFubini.fubini (pieces F f) K N (pairT x y)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ e)

/-- The same label works for every program computing the masked weights. -/
theorem nonzero_mask (gen : Generated M z) (v w : PTm 1 → PTm 1)
    (range : ∀ i, lt i N ∈ theory M z → lt (inst2 F i y) K ∈ theory M z)
    (factor : ∀ i, lt i N ∈ theory M z → (inst2 f i x ≐ qmul (v i) (w i)) ∈ theory M z)
    (agree : ∀ i j, lt i N ∈ theory M z → lt j N ∈ theory M z →
      (inst2 F i y ≐ inst2 F j y) ∈ theory M z → (v i ≐ v j) ∈ theory M z)
    (nz : neg (sum f N x ≐ qzero) ∈ theory M z) :
    ∃ a, lt a K ∈ theory M z ∧ ∀ (g : PTm 2) (u : PTm 1),
      (∀ i, lt i N ∈ theory M z →
        (inst2 g i u ≐ select (eqb (inst2 F i y) a) qzero (w i)) ∈ theory M z) →
      neg (sum g N u ≐ qzero) ∈ theory M z := by
  let A := pieces F f
  let t := pairT x y
  have all : neg (rowFirst A K N t ≐ qzero) ∈ theory M z := by
    have e := split gen range (fun i hi => ipra_fact [h := factor i hi] =>
      canonical_congr h (qmul_canonical _ _))
    ipra_derive [e,nz]
    exact .impI (nz.wk.impE (e.wk.eqSymm.eqTrans Prf.hyp0))
  obtain ⟨a,ha,live⟩ := nonzero_summand all
  have active : neg (row A a N t ≐ qzero) ∈ theory M z := by
    ipra_derive [live]
    exact .impI (live.wk.impE ((row_sum_at A a N t).eqTrans Prf.hyp0))
  obtain ⟨j,hj,ne⟩ := nonzero_summand active
  have atRow (i : PTm 1) : (inst2 (rowBody A) i (pairT a t) ≐
      select (eqb (inst2 F i y) a) qzero (inst2 f i x)) ∈ theory M z :=
    of_derivation .nil ((row_entry A a i t).eqTrans (piece_at F f a i x y))
  have hit : (inst2 F j y ≐ a) ∈ theory M z := by
    ipra_derive [ne,e := atRow j]
    ipra_cases eq_or_ne (inst2 F j y) a as [h,h] with [ne,e]
    · exact h
    exact .botE _ (ne.impE (e.eqTrans (select_zero _ _ _ (eqb_of_ne h))))
  refine ⟨a,ha,?_⟩
  intro g u mask
  have e : (row A a N t ≐ qmul (v j) (sum g N u)) ∈ theory M z := by
    apply scale gen
    intro i hi
    rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (eq_or_ne (inst2 F i y) a)) with on | off
    · have h := agree i j hi hj (ipra_fact [on,hit] => on.eqTrans hit.eqSymm)
      ipra_derive [on,h,p := atRow i,s := mask i hi,fact := factor i hi]
      have flag := eqb_of_eq on
      exact (p.eqTrans (select_one _ _ _ flag)).eqTrans (fact.eqTrans
        (qmul_congr h (s.eqTrans (select_one _ _ _ flag)).eqSymm))
    · ipra_derive [off,p := atRow i,s := mask i hi]
      have flag := eqb_of_ne off
      exact (p.eqTrans (select_zero _ _ _ flag)).eqTrans
        ((qmul_congr (.eqRefl _) (s.eqTrans (select_zero _ _ _ flag))).eqTrans (qmul_zero_right _)).eqSymm
  ipra_derive [active,e]
  exact .impI (active.wk.impE (e.wk.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))

#print axioms nonzero_summand
#print axioms nonzero_mask

end LeanProofs.IPRA.Analysis.GaussianGeneratedSum
