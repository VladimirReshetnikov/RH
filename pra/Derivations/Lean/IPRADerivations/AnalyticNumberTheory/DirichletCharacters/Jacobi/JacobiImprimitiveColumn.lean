import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiImprimitiveReflection
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiNumeratorProduct

/-! A positive-divisor column contributes the ordinary signed prefix
at the squarefree cofactor, multiplied by the literal Jacobi sign of
the divisor and the corresponding Möbius coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitiveColumn

open_ipra exports
open JacobiCharacter (positive negative)
open JacobiSquarefreePeel (squarefree)
open JacobiNumeratorProduct (squarefree_product)
open JacobiImprimitiveReflection
  (positiveBody negativeBody cofactorPositive cofactorNegative cofactor_positive_at cofactor_negative_at)
open JacobiPositiveMultiplePrefix (positiveMultiples positive_multiple_at)
open JacobiImprimitivePrefix (divisorColumn divisor_column_at)
open JacobiCoprimeMobius (coefficient)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (sum_add2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positive-index prefix with the usual shift from array indices to
character numerators. -/
def cofactorPrefix (f : PTm 2) (Q d : PTm n) : PTm n := ap2 (sumF (shiftBody f)) Q d

private def scaled (f : PTm 2) : PTm 2 := fstT (var 1)*inst2 f (var 0) (sndT (var 1))

private theorem scaled_at (f : PTm 2) (A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaled f) i (pairT A x) ≐ A*inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT A x] (scaled f) ≐ _
  simp only [scaled, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair _ _) (congrInst2 f (.eqRefl _) (snd_pair _ _))

private theorem scaled_sum (f : PTm 2) (N A x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scaled f)) N (pairT A x) ≐ A*ap2 (sumF f) N x := by
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [inside]
  exact scaled_at f _ _ _

private theorem sum_linear_pair (f g r : PTm 2) (L a b x y : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      (inst2 r (var 0) (Syn.shift y) ≐
        Syn.shift a*inst2 f (var 0) (Syn.shift x)+Syn.shift b*inst2 g (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ap2 (sumF r) L y ≐ a*ap2 (sumF f) L x+b*ap2 (sumF g) L x := by
  have summed := sum_add2 (scaled f) (scaled g) r (K := L) (x := pairT a x) (x' := pairT b x)
    (z := y) (by
      ipra_enter [inside]
      exact ((rows.allOpen.wk).impE inside).eqTrans
        (congrAdd (scaled_at f _ _ _).eqSymm (scaled_at g _ _ _).eqSymm))
  exact summed.eqTrans (congrAdd (scaled_sum f L a x) (scaled_sum g L b x))

private theorem multiple_parts_at (d e i : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (free : Γ ⊢[PRAAx] squarefree d) :
    let P := inst2 (shiftBody cofactorPositive) i d
    let N := inst2 (shiftBody cofactorNegative) i d
    Γ ⊢[PRAAx] (inst2 (positiveMultiples cofactorPositive) i (pairT e d) ≐
      positive d e*P+negative d e*N) ⋏
      (inst2 (positiveMultiples cofactorNegative) i (pairT e d) ≐
        positive d e*N+negative d e*P) := by
  intro P N
  let w := pred d*succ i
  have read : Γ ⊢[PRAAx] pred d*(e*succ i) ≐ e*w := by unfold w; ipra_ring
  have pMove := positive_multiple_at cofactorPositive e d i he
  have nMove := positive_multiple_at cofactorNegative e d i he
  rw [cofactor_positive_at] at pMove
  rw [cofactor_negative_at] at nMove
  have pRead : Γ ⊢[PRAAx] positive d w ≐ P := by
    change Γ ⊢[PRAAx] positive d w ≐ inst2 (shiftBody cofactorPositive) i d
    rw [inst2_shiftBody, cofactor_positive_at]
    exact .eqRefl _
  have nRead : Γ ⊢[PRAAx] negative d w ≐ N := by
    change Γ ⊢[PRAAx] negative d w ≐ inst2 (shiftBody cofactorNegative) i d
    rw [inst2_shiftBody, cofactor_negative_at]
    exact .eqRefl _
  have pos := congrInst2 positiveBody read (.eqRefl d)
  have neg := congrInst2 negativeBody read (.eqRefl d)
  have product := squarefree_product d e w odd free
  rw [show inst2 positiveBody (pred d*(e*succ i)) d = positive d (pred d*(e*succ i)) by simp [inst2, positiveBody],
    show inst2 positiveBody (e*w) d = positive d (e*w) by simp [inst2, positiveBody]] at pos
  rw [show inst2 negativeBody (pred d*(e*succ i)) d = negative d (pred d*(e*succ i)) by simp [inst2, negativeBody],
    show inst2 negativeBody (e*w) d = negative d (e*w) by simp [inst2, negativeBody]] at neg
  exact .andI (pMove.eqTrans (pos.eqTrans (product.andE₁.eqTrans
    (congrAdd (congrMul (.eqRefl _) pRead) (congrMul (.eqRefl _) nRead)))))
    (nMove.eqTrans (neg.eqTrans (product.andE₂.eqTrans
      (congrAdd (congrMul (.eqRefl _) nRead) (congrMul (.eqRefl _) pRead)))))

/-- Reindexed positive multiples reduce to the ordinary two sign
prefixes at the same squarefree modulus. -/
theorem multiple_prefix_parts (d e Q : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (free : Γ ⊢[PRAAx] squarefree d) :
    let P := cofactorPrefix cofactorPositive Q d
    let N := cofactorPrefix cofactorNegative Q d
    Γ ⊢[PRAAx] (ap2 (sumF (positiveMultiples cofactorPositive)) Q (pairT e d) ≐
      positive d e*P+negative d e*N) ⋏
      (ap2 (sumF (positiveMultiples cofactorNegative)) Q (pairT e d) ≐
        positive d e*N+negative d e*P) := by
  intro P N
  refine .andI (sum_linear_pair _ _ _ Q (positive d e) (negative d e) d (pairT e d) ?_)
    (sum_linear_pair _ _ _ Q (positive d e) (negative d e) d (pairT e d) ?_)
  · ipra_enter [inside] with [he, odd, free] using
      [JacobiCharacter.subst_positive, JacobiCharacter.subst_negative, Mobius.sq, subst_ap2]
    exact (multiple_parts_at (Syn.shift d) (Syn.shift e) (var 0) he odd free).andE₁
  · ipra_enter [inside] with [he, odd, free] using
      [JacobiCharacter.subst_positive, JacobiCharacter.subst_negative, Mobius.sq, subst_ap2]
    exact (multiple_parts_at (Syn.shift d) (Syn.shift e) (var 0) he odd free).andE₂

/-- The signed divisor columns in the imprimitive expansion consist
of ordinary cofactor prefixes with explicit scalar weights. -/
theorem reflected_column_parts (s : PTm 2) (X b d e : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (free : Γ ⊢[PRAAx] squarefree d) :
    let Q := quo X e
    let P := cofactorPrefix cofactorPositive Q d
    let N := cofactorPrefix cofactorNegative Q d
    Γ ⊢[PRAAx] (inst2 (divisorColumn s cofactorPositive) e (pairT X (pairT b d)) ≐
      coefficient s b e*(positive d e*P+negative d e*N)) ⋏
      (inst2 (divisorColumn s cofactorNegative) e (pairT X (pairT b d)) ≐
        coefficient s b e*(positive d e*N+negative d e*P)) := by
  intro Q P N
  have parts := multiple_prefix_parts d e Q he odd free
  exact .andI ((divisor_column_at s cofactorPositive X b d e).eqTrans (congrMul (.eqRefl _) parts.andE₁))
    ((divisor_column_at s cofactorNegative X b d e).eqTrans (congrMul (.eqRefl _) parts.andE₂))

#print axioms reflected_column_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitiveColumn
