import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryPack

/-! A uniform cardinality bound for a list separated by the
ternary words of its matrix entries. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero


variable {M : PTm 2} {x L : PTm n}

def uniqueAt (M : PTm 2) (x L N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    word (Syn.shift N) (inst2 M (var 0) (Syn.shift x)) ≐
      word (Syn.shift N) (inst2 M (Syn.shift i) (Syn.shift x)) ⟶ var 0 ≐ Syn.shift i)

def separates (M : PTm 2) (x L N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ uniqueAt M (Syn.shift x) (Syn.shift L) (Syn.shift N) (var 0))

ipra_subst uniqueAt [Syn.subst_shift,Syn.shift_subst,subst_word,subst_inst2]
ipra_subst separates [Syn.subst_shift,Syn.shift_subst,subst_uniqueAt]

theorem determined (h : Γ ⊢[PRAAx] separates M x L N) (hi : Γ ⊢[PRAAx] lt i L)
    (hj : Γ ⊢[PRAAx] lt j L) (e : Γ ⊢[PRAAx] word N (inst2 M j x) ≐ word N (inst2 M i x)) :
    Γ ⊢[PRAAx] j ≐ i := by
  have g : Γ ⊢[PRAAx] uniqueAt M x L N i := by
    ipra_elim h at i with [hi] using [separates,subst_uniqueAt]
  ipra_elim g at j with [hj,e] using [uniqueAt,subst_word,subst_inst2]

def lab (M : PTm 2) : PTm 2 :=
  word (fstT (var 1)) (inst2 M (var 0) (sndT (sndT (var 1))))

def test (M : PTm 2) : PTm 2 :=
  monus one (eqb (inst2 (lab M) (var 0) (sndT (var 1))) (fstT (var 1)))

def decode (M : PTm 2) : PTm 2 :=
  Search.mu (test M) (fstT (sndT (var 1))) (pairT (var 0) (var 1))

def tag (x L N : PTm n) := pairT N (pairT L x)
ipra_subst tag

theorem lab_at (M : PTm 2) (x L N i : PTm n) :
    Γ ⊢[PRAAx] inst2 (lab M) i (tag x L N) ≐ word N (inst2 M i x) := by
  ipra_eval [lab,tag,subst_word,subst_inst2]
  have e : Γ ⊢[PRAAx] inst2 M i (sndT (sndT (tag x L N))) ≐ inst2 M i x :=
    congrInst2 M (.eqRefl _) ((congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _))
  change Γ ⊢[PRAAx] word N (inst2 M i (sndT (sndT (tag x L N)))) ≐ _
  ipra_rw [e] using [subst_word]

theorem test_at (M : PTm 2) (z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (test M) i (pairT j z) ≐ monus one (eqb (inst2 (lab M) i z) j) := by
  ipra_eval [test,subst_eqb,subst_inst2]
  have l : inst2 (lab M) i z = word (fstT z) (inst2 M i (sndT (sndT z))) := by
    change Syn.subst ![i,z] (lab M) = _
    simp only [lab,subst_word,subst_fstT,subst_sndT,subst_inst2,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [l]
  change Γ ⊢[PRAAx] monus one (eqb (word (fstT z) (inst2 M i (sndT (sndT (sndT (pairT j z)))))) j) ≐ _
  ipra_rw [snd_pair] using [subst_eqb,subst_inst2,subst_word]

theorem decode_at (M : PTm 2) (x L N j : PTm n) :
    Γ ⊢[PRAAx] inst2 (decode M) j (tag x L N) ≐ Search.mu (test M) L (pairT j (tag x L N)) := by
  ipra_eval [decode,tag,Search.mu]

theorem cancel (h : Γ ⊢[PRAAx] separates M x L N) (hi : Γ ⊢[PRAAx] lt i L) :
    let z := tag x L N
    Γ ⊢[PRAAx] inst2 (decode M) (inst2 (lab M) i z) z ≐ i := by
  let z := tag x L N
  have u := (test_at (Γ := Γ) M z i (inst2 (lab M) i z)).eqTrans
    ((congrMonus (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (monus_self _))
  have b := Search.search_found (f := test M) u hi
  have d := Common.eq_of_eqb_compl_zero ((test_at _ _ _ _).eqSymm.eqTrans b.andE₂.andE₁)
  exact (decode_at _ _ _ _ _).eqTrans (determined h hi b.andE₁
    ((lab_at _ _ _ _ _).eqSymm.eqTrans (d.eqTrans (lab_at _ _ _ _ _))))

theorem card (h : Γ ⊢[PRAAx] separates M x L N) : Γ ⊢[PRAAx] le L (size N) := by
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (SpreadResidueInjection.count_lower (lab M) (decode M) one _ _ (tag x L N) zero one ?_)
  ipra_enter [hi] with [h] using [subst_separates,subst_size,subst_tag]
  exact .andI (lt_congr (lab_at _ _ _ _ _).eqSymm (.eqRefl _) (word_lt _ _))
    (.andI (cancel h hi) (by simp [inst2]; exact le_refl _))

#print axioms cancel
#print axioms card
#print axioms determined
#print axioms lab_at
#print axioms test_at
#print axioms decode_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
