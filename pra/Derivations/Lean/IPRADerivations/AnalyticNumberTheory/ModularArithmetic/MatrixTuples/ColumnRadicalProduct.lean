import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadical
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Multiplication of two radical elements adds their upper-right blocks -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open PackedRectangle (size add mul unit unit_lt mul_unit unit_mul horizontal_eq horizontal_triangular
  vertical vertical_lt vertical_mul_right vertical_add vertical_eq add_eq zero_mul_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b X Y : PTm n}

theorem radical_product (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] le b N) (hy : Γ ⊢[PRAAx] lt Y (size p b (monus N b))) :
    Γ ⊢[PRAAx] mul p N N N (radicalCode p N b X) (radicalCode p N b Y) ≐
      radicalCode p N b (add p b (monus N b) Y X) := by
  let t := monus N b
  have h := le_trans Common.one_le_two hp
  have e := eq_add_of_le hb
  have l := vertical_lt b (unit p b) zero h e
  have r := vertical_lt t X (unit p t) h e
  refine (horizontal_triangular _ _ _ _ hp e l).eqTrans (horizontal_eq _ _ _ (mul_unit hp l) ?_)
  have f := (vertical_mul_right b t (unit p b) zero Y h e).eqTrans
    (vertical_eq _ _ _ _ (unit_mul hp hy) (zero_mul_matrix _ _ _ _ h))
  refine (add_eq _ _ _ f (mul_unit hp r)).eqTrans ((vertical_add _ _ _ _ _ h e).eqTrans ?_)
  exact vertical_eq _ _ _ _ (.eqRefl _) ((PackedRectangle.add_comm _ _ _ _ h).eqTrans
    (PackedRectangle.add_zero h (unit_lt t h)))

#print axioms radical_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
