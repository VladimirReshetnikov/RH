import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnHyperplaneRadical
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnDisjointReduction

/-! # Strong induction on the radical rank, leaving only disjoint images -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size)
open LeanProofs.IPRA.Foundations.BoundedSyntax
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z k : PTm n} {D W : PTm 2}

private def zeroSyntax (D W : PTm 2) (p N a z : PTm n) : BFm n :=
  .all (Tuple.total p N one) (.eq
    (cosetSum D W (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift z) (var 0)) scalarZero)

private def smallerSyntax (D W : PTm 2) (p N k z : PTm n) : BFm n :=
  .all k (.imp (.le one (var 0)) (.imp (.le (var 0) (monus (Syn.shift N) (var 0)))
    (zeroSyntax D W (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift z))))

private theorem smaller_formula (D W : PTm 2) (p N k z : PTm n) :
    formula (smallerSyntax D W p N k z) = smallerCosets D W p N k z := by
  simp [smallerSyntax,zeroSyntax,smallerCosets,allCosetsZero,formula,BFm.le,le,Syn.shift,Tuple.subst_total]

private theorem smaller_zero (D W : PTm 2) (p N z : PTm n) :
    Γ ⊢[PRAAx] smallerCosets D W p N zero z := by
  unfold smallerCosets
  ipra_enter [hk,hb,_hl] using [subst_allCosetsZero]
  exact not_succ_le_self zero _ (le_trans hb (le_of_lt hk))

theorem disjoint_rank (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (v : Γ ⊢[PRAAx] components D W p N z)
    (d : Γ ⊢[PRAAx] disjointAt D W p N b z) (ih : Γ ⊢[PRAAx] smallerCosets D W p N b z) :
    Γ ⊢[PRAAx] allCosetsZero D W p N b z := by
  unfold allCosetsZero
  ipra_enter [hg] with [hf,hb,hl,v,d,ih] using [subst_field,Tuple.subst_total,subst_components,
    subst_cosetSum,subst_disjointAt,subst_smallerCosets]
  exact coset_reduce hf hb hl hg v d ih

/-- All positive ranks up to half the dimension may use cancellation
at every smaller positive rank. -/
def rankReduction (D W : PTm 2) (p N z : PTm n) :=
  Fm.all (le one (var 0) ⟶ le (var 0) (monus (Syn.shift N) (var 0)) ⟶
    smallerCosets D W (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift z) ⟶
    allCosetsZero D W (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift z))

ipra_subst rankReduction [Syn.shift_subst,Syn.subst_shift,subst_smallerCosets,subst_allCosetsZero]

private theorem smaller_step (r : Γ ⊢[PRAAx] rankReduction D W p N z)
    (ih : Γ ⊢[PRAAx] smallerCosets D W p N k z) :
    Γ ⊢[PRAAx] smallerCosets D W p N (succ k) z := by
  unfold smallerCosets
  ipra_enter [hk,hb,hl] with [r,ih] using [subst_allCosetsZero,subst_rankReduction,subst_smallerCosets]
  ipra_cases (Order.lt_succ_cases hk) as [lt,e] with [r,ih,hb,hl]
  · exact smallerCosets_at ih lt hb hl
  ipra_rw [e.eqSymm] at ih using [subst_smallerCosets]
  ipra_elim r at (var 0) with [hb,hl,ih] using [rankReduction,subst_smallerCosets,subst_allCosetsZero]

theorem coset_rank_induction (k : PTm n) (r : Γ ⊢[PRAAx] rankReduction D W p N z) :
    Γ ⊢[PRAAx] smallerCosets D W p N k z := by
  have all : Γ ⊢[PRAAx] Fm.all (formula (smallerSyntax D W (Syn.shift p) (Syn.shift N) (var 0)
      (Syn.shift z))) := by
    refine Foundations.BoundedSyntaxInduction.induction_of_formula _ (smaller_formula _ _ _ _ _ _) ?_ ?_
    · ipra_simpa_inst [subst_smallerCosets] using smaller_zero (Γ := Γ) D W p N z
    · have h := r.shift
      simp only [Fm.shift,subst_rankReduction] at h
      simpa only [subst_smallerCosets,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using
        smaller_step h.wk (k := var 0) (p := Syn.shift p) (N := Syn.shift N) (z := Syn.shift z) Prf.hyp0
  ipra_simpa_inst [smaller_formula,subst_smallerCosets] using all.allE k

theorem disjoint_induction (k : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (v : Γ ⊢[PRAAx] components D W p N z) (d : Γ ⊢[PRAAx] disjointCosets D W p N z) :
    Γ ⊢[PRAAx] smallerCosets D W p N k z := by
  apply coset_rank_induction
  unfold rankReduction
  ipra_enter [hb,hl,ih] with [hf,v,d] using [subst_field,subst_components,subst_disjointCosets,
    subst_smallerCosets,subst_allCosetsZero]
  exact disjoint_rank hf hb hl v (disjointCosets_at d hb hl) ih

theorem half_coset_zero (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (d : Γ ⊢[PRAAx] disjointCosets D W p N z) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero :=
  allCosetsZero_at (smallerCosets_at (disjoint_induction N hf v d) (half_proper hb hl) hb hl) hg

private theorem resize_sum (e : Γ ⊢[PRAAx] a ≐ monus N b)
    (h : Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero) :
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket D W)) (size p b a)
      (pairT (leftData p N b g) (tupleData p N z)) ≐ scalarZero := by
  have r : Γ ⊢[PRAAx] size p b a ≐ size p b (monus N b) :=
    congrAp2 powF e (.eqRefl (pw p b))
  unfold cosetSum at h
  exact (RationalSumSegments.sum_congr _ r (.eqRefl _)).eqTrans h

theorem canonical_disjoint_coset (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] lt b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (d : Γ ⊢[PRAAx] disjointCosets degreeCode lowerCode p N (canonicalData p N)) :
    Γ ⊢[PRAAx] cosetSum degreeCode lowerCode p N b (canonicalData p N) g ≐ scalarZero := by
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  ipra_cases (lt_or_le (monus N b) b) as [big,small] with [hf,hb,h,hg,d,v]
  · have e := eq_add_of_le (le_of_lt h)
    have r := (congrMonus e (.eqRefl _)).eqTrans (add_monus _ _)
    have l := le_congr (.eqRefl _) r.eqSymm (le_of_lt big)
    have a := (dualTuple_read hf e hg).andE₁
    exact (canonical_swap_coset hf e hg).eqTrans
      (resize_sum r.eqSymm
        (half_coset_zero hf (Common.one_le_monus_of_lt _ _ h) l a v d))
  exact half_coset_zero hf hb small hg v d

/-- It suffices to handle matrices with full-column-rank lower-left block
at positive ranks b ≤ N − b. -/
theorem canonical_disjoint_radical (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (d : Γ ⊢[PRAAx] disjointCosets degreeCode lowerCode p N (canonicalData p N)) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p b) (monus N b))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact (radical_rotate hf (le_of_lt h) hi hj v).eqTrans
    (canonical_disjoint_coset hf hb h (tupleMul_lt hf hj hi) d)

#print axioms canonical_disjoint_radical
#print axioms canonical_disjoint_coset
#print axioms half_coset_zero
#print axioms disjoint_rank
#print axioms disjoint_induction
#print axioms coset_rank_induction

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
