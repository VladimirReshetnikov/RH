import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixPermutation

/-! # The affine change of variables for an arbitrary parabolic tuple

Inverting the upper block uses only membership in the tuple group.
The inverse reindexing reads the free rectangle itself on the
survivor list. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field belongs_of_valid)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)
open PackedRectangle
  (size triangular subst_triangular frameTest subst_frameTest frameTest_of frameInverse
   frameInverse_spec triangular_frame affineLeft affineLeftData affineLeft_at affineLeft_after_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m A T Z g X E : PTm n}

theorem tupleWord_frame (hf : Γ ⊢[PRAAx] field p N) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] frameTest p N N (tupleWord p N g) ≐ one := by
  have inv := packed_code_inverse hf (belongs_of_valid hf.andE₁ (Tuple.code_valid hg))
  exact frameTest_of (code_lt _ hf.andE₁ hf.andE₂.andE₁) inv.andE₁

theorem parabolic_frame (hf : Γ ⊢[PRAAx] field p N) (hm : Γ ⊢[PRAAx] le m N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] tupleWord p N g ≐ triangular p N m (monus N m) A Z T) :
    Γ ⊢[PRAAx] frameTest p m m A ≐ one := by
  have h := tupleWord_frame hf hg
  ipra_rw [a] at h using [subst_frameTest]
  exact triangular_frame hf.andE₁ (eq_add_of_le hm) h

theorem parabolic_read (hf : Γ ⊢[PRAAx] field p N) (hm : Γ ⊢[PRAAx] le m N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (ht : Γ ⊢[PRAAx] lt T (size p (monus N m) (monus N m)))
    (a : Γ ⊢[PRAAx] tupleWord p N g ≐ triangular p N m (monus N m) A Z T)
    (r : Γ ⊢[PRAAx] PackedRectangle.mul p m m m A E ≐ PackedRectangle.unit p m)
    (hx : Γ ⊢[PRAAx] lt X (size p m (monus N m))) :
    let f := PrimaryFamily.samplesAt leftRadical (affineLeft true)
    let u := affineLeftData p m (monus N m) A E Z
    let v := PrimaryFamily.sampleData p N (leftData p N m g) u
    Γ ⊢[PRAAx] packedWord p N (inst2 f X v) ≐ triangular p N m (monus N m) A X T := by
  intro f u v
  let Y := inst2 (affineLeft true) X u
  have l := radical_tuple_lt Y hf hm
  have e := leftRadical_at (Γ := Γ) p N m g Y
  have h := lt_congr e.eqSymm (.eqRefl _) (range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hg).andE₁ l)
  refine (PrimaryFamily.sample_word hf h).eqTrans ?_
  ipra_rw [e] using [subst_tupleWord]
  refine (tupleWord_product hf hg l).eqTrans ?_
  refine (PackedRectangle.mul_eq _ _ _ _ a (radical_tuple_code Y hf hm)).eqTrans ?_
  refine (triangular_radical _ _ _ hf.andE₁ hm ht).eqTrans ?_
  have eq := (affineLeft_at (Γ := Γ) p m (monus N m) A E Z Y).eqSymm.eqTrans
    (affineLeft_after_inverse Z hf.andE₁ r hx)
  ipra_rw [eq] using [subst_triangular]

#print axioms tupleWord_frame
#print axioms parabolic_frame
#print axioms parabolic_read

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
