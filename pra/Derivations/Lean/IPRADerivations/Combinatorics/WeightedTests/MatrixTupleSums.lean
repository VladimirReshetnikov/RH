import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors

/-! # Separated rational sums over simultaneous matrix ranks

Restricting the other coordinate to zero leaves a sum on the chosen
factor. A function independent of the other coordinate contributes
once for each rank there. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCartesianSums (tensor_read sum_product subst_data)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_recode multiply_one_left multiply_zero_left)
open RationalFiniteSum (sum sum_well_formed)
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarZero)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)
open RationalPermutationSum (byValue)
open RationalSumConstants (constantBody sum_constant)
open RationalSumSingle (supportedAt sum_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y z : PTm n} {F G H : PTm 2}

def factorSize (side : Bool) (q p d f : PTm n) := Tuple.total (factorModulus side q p) d f
ipra_subst factorSize [Tuple.subst_total,subst_factorModulus]

def separated (side : Bool) (F G H : PTm 2) (q p d f x y z : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    rationalEq (multiply
      (inst2 G (factorRank (!side) (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)) (Syn.shift y))
      (inst2 H (factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)) (Syn.shift z)))
      (inst2 F (var 0) (Syn.shift x)))

theorem sum_separated (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (read : Γ ⊢[PRAAx] separated side F G H q p d f x y z) :
    Γ ⊢[PRAAx] sum F (total q p d f) x ≐
      multiply (sum G (factorSize (!side) q p d f) y) (sum H (factorSize side q p d f) z) := by
  have perm := permutes_product d f hq hp
  have size := total_product d f hq hp
  cases side
  · refine Prf.eqTrans (sum_product size perm ?_) (multiply_commutative _ _)
    unfold byValue
    ipra_enter [hi] with [hp] using [subst_inst2,subst_rationalEq,subst_data,subst_args,Tuple.subst_total]
    refine rationalEq_trans (rationalEq_of_eq (tensor_read _ _ _ _ (toProduct_at _ _ _ _ _)
      (rightRank_lt hp hi))) ?_
    exact rationalEq_trans (rationalEq_of_eq (multiply_commutative _ _)) (read.allOpen.wk.impE hi)
  · refine sum_product size perm ?_
    unfold byValue
    ipra_enter [hi] with [hp] using [subst_inst2,subst_rationalEq,subst_data,subst_args,Tuple.subst_total]
    exact rationalEq_trans (rationalEq_of_eq (tensor_read _ _ _ _ (toProduct_at _ _ _ _ _)
      (rightRank_lt hp hi))) (read.allOpen.wk.impE hi)

def lifted (side : Bool) (F H : PTm 2) (q p d f x z : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    rationalEq (inst2 H (factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0))
      (Syn.shift z)) (inst2 F (var 0) (Syn.shift x)))

def concentrated (side : Bool) (F H : PTm 2) (q p d f x z : PTm n) :=
  let read (s : Bool) := factorRank s (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    ((read (!side) ≐ zero) ⟶ rationalEq (inst2 H (read side) (Syn.shift z))
      (inst2 F (var 0) (Syn.shift x))) ⋏
    (neg (read (!side) ≐ zero) ⟶ (inst2 F (var 0) (Syn.shift x) ≐ scalarZero)))

ipra_subst lifted [subst_inst2,subst_rationalEq,subst_factorRank,Syn.shift_subst,Syn.subst_shift]
ipra_subst concentrated [subst_inst2,subst_rationalEq,subst_scalarZero,subst_factorRank,
  Syn.shift_subst,Syn.subst_shift]

private def spike : PTm 2 := natCode (eqb (var 0) zero)

private theorem spike_at (i : PTm n) : Γ ⊢[PRAAx] inst2 spike i zero ≐ natCode (eqb i zero) := by
  ipra_eval [spike,subst_natCode,subst_eqb]

private theorem spike_sum {B : PTm n} (h : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] sum spike B zero ≐ scalarOne := by
  refine sum_value _ _ _ _ _ h ?_ ((spike_at _).eqTrans (natCode_congr (eqb_of_eq (.eqRefl _))))
    (normalize_well_formed _ one (le_refl one))
  unfold supportedAt
  ipra_enter [_hi,ne] using [subst_inst2,subst_scalarZero]
  exact (spike_at _).eqTrans (natCode_congr (eqb_of_ne ne))

theorem sum_concentrated {side : Bool} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (read : Γ ⊢[PRAAx] concentrated side F H q p d f x z) :
    Γ ⊢[PRAAx] sum F (total q p d f) x ≐ sum H (factorSize side q p d f) z := by
  have pos : Γ ⊢[PRAAx] le one (factorSize (!side) q p d f) := by
    cases side
    · exact Tuple.total_pos d f hp
    · exact Tuple.total_pos d f hq
  refine (sum_separated (G := spike) (y := zero) side hq hp ?_).eqTrans
    ((multiply_congr (spike_sum pos) (.eqRefl _)).eqTrans ((multiply_one_left _).eqTrans
      (normalize_fixed_point _ (sum_well_formed _ _ _))))
  unfold separated
  ipra_enter [hi] using [subst_inst2,subst_multiply,subst_rationalEq,subst_factorRank]
  have h := read.allOpen.wk.impE hi
  ipra_scope i sh Δ shifting [q,p,d,f]
  ipra_cases (eq_or_ne (factorRank (!side) q' p' d' f' i) zero) as [hit,miss] with [h]
  · have e := (spike_at _).eqTrans (natCode_congr (eqb_of_eq hit))
    exact rationalEq_trans (rationalEq_of_eq ((multiply_congr e (.eqRefl _)).eqTrans
      (multiply_one_left _))) (rationalEq_trans (rationalEq_recode _) (h.andE₁.impE hit))
  · have e := (spike_at _).eqTrans (natCode_congr (eqb_of_ne miss))
    exact rationalEq_of_eq ((multiply_congr e (.eqRefl _)).eqTrans
      ((multiply_zero_left _).eqTrans (h.andE₂.impE miss).eqSymm))

theorem sum_lifted {side : Bool} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (read : Γ ⊢[PRAAx] lifted side F H q p d f x z) :
    Γ ⊢[PRAAx] sum F (total q p d f) x ≐
      multiply (natCode (factorSize (!side) q p d f)) (sum H (factorSize side q p d f) z) := by
  have e (B : PTm n) : Γ ⊢[PRAAx] sum constantBody B scalarOne ≐ natCode B :=
    (sum_constant _ _ (normalize_well_formed _ one (le_refl one))).eqTrans
      ((multiply_one_left _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ one (le_refl one))))
  refine (sum_separated side hq hp ?_).eqTrans (multiply_congr (e _) (.eqRefl _))
  unfold separated
  ipra_enter [hi] using [subst_inst2,subst_multiply,subst_rationalEq,subst_factorRank,
    RationalGaussianEmbedding.subst_scalarOne]
  simp only [constantBody,inst2,Syn.subst_var,Matrix.cons_val_one]
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_left _))
    (rationalEq_trans (rationalEq_recode _) (read.allOpen.wk.impE hi))

#print axioms sum_lifted
#print axioms sum_concentrated

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
