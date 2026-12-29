import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRectangularBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnStable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesHead

/-! # A stable prefix in coordinates adapted to an invariant frame -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open GRH (coef_congr)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a P V I A T : PTm n}

private theorem stable_of_inclusion (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] le a N) (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hT : Γ ⊢[PRAAx] lt T (size p a a))
    (e : Γ ⊢[PRAAx] PackedRectangle.mul p N N a A (headIn p a (monus N a)) ≐
      PackedRectangle.mul p N a a (headIn p a (monus N a)) T) :
    Γ ⊢[PRAAx] stable p N (matrix p N A) a := by
  unfold stable
  ipra_enter [hj] with [hp,ha,hA,hT,e] using [subst_size,subst_matrix,GRH.SpreadSingular.subst_column,
    subst_mul,subst_headIn]
  have split := eq_add_of_le ha
  have col := (column_mul_headIn hp split hA hj).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) e (.eqRefl _)).eqTrans (column_headIn_mul hp split hT hj))
  exact lt_congr ((matrix_at _ hp (lt_of_lt_of_le hj ha)).eqTrans col).eqSymm (.eqRefl _)
    (PackedRectangle.column_lt _ _ _ (le_trans Common.one_le_two hp))

/-- If AP = PT, every basis extending P makes the first a coordinates invariant. -/
theorem frame_stability (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] le a N)
    (hP : Γ ⊢[PRAAx] lt P (size p N a))
    (c : Γ ⊢[PRAAx] basisChange p N (horizontal p N a P V) I)
    (eq : Γ ⊢[PRAAx] PackedRectangle.mul p N a a P T ≐ PackedRectangle.mul p N N a A P) :
    Γ ⊢[PRAAx] stable p N (matrix p N (PackedRectangle.mul p N N N I
      (PackedRectangle.mul p N N N A (horizontal p N a P V)))) a := by
  let K := horizontal p N a P V
  let E := headIn p a (monus N a)
  have hp := hf.andE₁
  have u := le_trans Common.one_le_two hp
  have split := eq_add_of_le ha
  have bound : Γ ⊢[PRAAx] lt E (size p N a) := headIn_lt u split
  have first : Γ ⊢[PRAAx] PackedRectangle.mul p N N a K E ≐ P := horizontal_first V hp split hP
  have back : Γ ⊢[PRAAx] PackedRectangle.mul p N N a I P ≐ E :=
    (mul_eq _ _ _ _ (.eqRefl _) first.eqSymm).eqTrans (frame_recovers hp c.andE₂.andE₂ bound)
  have step : Γ ⊢[PRAAx] PackedRectangle.mul p N N a (PackedRectangle.mul p N N N A K) E ≐
      PackedRectangle.mul p N a a P T :=
    (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) first).eqTrans eq.eqSymm)
  -- Multiplying T by the identity supplies a bounded code for the restriction.
  refine stable_of_inclusion hp ha (mul_lt _ _ _ _ _ u) (mul_lt a a a (PackedRectangle.unit p a) T u) ?_
  refine (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) step).eqTrans ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans ?_))
  exact (mul_eq _ _ _ _ (back.eqTrans (mul_unit hp bound).eqSymm) (.eqRefl _)).eqTrans
    (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u)

#print axioms frame_stability

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
