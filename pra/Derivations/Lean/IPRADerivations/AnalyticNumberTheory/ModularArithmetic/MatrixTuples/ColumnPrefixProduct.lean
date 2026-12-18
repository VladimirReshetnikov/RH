import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTuple

/-! # Reading a parabolic translate of the block radical

Right multiplication by the radical leaves the diagonal blocks
unchanged and replaces the upper rectangle Z by Z + D X. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.Algebra.FiniteFields (companionMatrix)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open PackedRectangle (size add mul unit mul_unit horizontal_eq horizontal_triangular triangular
  vertical_lt vertical_mul_right vertical_add vertical_eq add_eq zero_mul_matrix copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b d H r T X Z g : PTm n}

theorem triangular_radical (D X Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] le b N) (ht : Γ ⊢[PRAAx] lt T (size p (monus N b) (monus N b))) :
    let t := monus N b
    Γ ⊢[PRAAx] mul p N N N (triangular p N b t D Z T) (radicalCode p N b X) ≐
      triangular p N b t D (add p b t Z (mul p b b t D X)) T := by
  let t := monus N b
  have h := le_trans Common.one_le_two hp
  have e := eq_add_of_le hb
  have l := vertical_lt b D zero h e
  have r := vertical_lt t Z T h e
  refine (horizontal_triangular _ _ _ _ hp e l).eqTrans (horizontal_eq _ _ _ (mul_unit hp l) ?_)
  have f := (vertical_mul_right b t D zero X h e).eqTrans
    (vertical_eq _ _ _ _ (.eqRefl _) (zero_mul_matrix _ _ _ _ h))
  refine (add_eq _ _ _ f (mul_unit hp r)).eqTrans ((vertical_add _ _ _ _ _ h e).eqTrans ?_)
  exact vertical_eq _ _ _ _ (PackedRectangle.add_comm _ _ _ _ h)
    ((PackedRectangle.add_comm _ _ _ _ h).eqTrans (PackedRectangle.add_zero h ht))

theorem prefix_product (X : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (ht : Γ ⊢[PRAAx] lt T (size p (monus (d*r) (d*b)) (monus (d*r) (d*b))))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p (d*r) one))
    (a : Γ ⊢[PRAAx] tupleWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T Z) :
    let N := d*r
    let i := d*b
    let t := monus N i
    let D := copies p d b (companionMatrix p d H)
    let u := inst2 (Tuple.permutation false) (radicalTuple p N i X) (pairT g (Tuple.args p N one))
    Γ ⊢[PRAAx] tupleWord p N u ≐
      blockCode p N i (standard p d H r) T (add p i t Z (mul p i i t D X)) := by
  have hf := companion_field h (le_trans hl hb)
  have hi := mul_le_mul_left d hb
  have e := blockCode_copies (companionMatrix p d H) T Z (base h) h.andE₂.andE₁ hb
  refine (tupleWord_product hf hg (radical_tuple_lt X hf hi)).eqTrans ?_
  refine (PackedRectangle.mul_eq _ _ _ _ (a.eqTrans e) (radical_tuple_code X hf hi)).eqTrans ?_
  exact (triangular_radical _ _ _ (base h) hi ht).eqTrans
    (blockCode_copies _ _ _ (base h) h.andE₂.andE₁ hb).eqSymm

#print axioms triangular_radical
#print axioms prefix_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
