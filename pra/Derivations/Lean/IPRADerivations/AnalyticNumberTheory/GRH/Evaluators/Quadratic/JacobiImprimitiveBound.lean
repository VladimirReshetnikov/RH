import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiImprimitiveColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.GroupAlgebraSigned

/-! A uniform natural bound on the squarefree reflected prefixes pays
one copy per positive divisor index of the imprimitive square root. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitiveBound

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory
open JacobiCharacter (positive negative parts_bounded)
open JacobiSquarefreePeel (squarefree)
open JacobiCoprimeMobius (positiveMobius negativeMobius coefficient)
open JacobiImprimitivePrefix (masked_at divisorColumn divisorPrefix divisor_column_at)
open JacobiImprimitiveReflection
  (positiveBody negativeBody cofactorPositive cofactorNegative reflectedPositive reflectedNegative literal_row literal_prefix_expansion)
open JacobiImprimitiveColumn (cofactorPrefix reflected_column_parts)
open DyadicCharacterReflection (reflectedBody)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff
  (absd absd_le absd_congr absd_shift_eq absd_scale_eq absd_sum adB inst2_adB)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN mu_parts_sum)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst reflectedPositive
ipra_subst reflectedNegative

private theorem cofactor_reflection (d Q : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] (reflectedPositive Q d ≐ cofactorPrefix cofactorPositive Q d) ⋏
      (reflectedNegative Q d ≐ cofactorPrefix cofactorNegative Q d) := by
  apply LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds.sum_congr_pair
  ipra_enter [inside] with [hd]
  let i : PTm (n+1) := var 0
  let D := Syn.shift d
  let L := Syn.shift Q
  let Δ := lt i L :: Γ.map Fm.shift
  have m : Δ ⊢[PRAAx] (D*(one*one)) ≐ D := by ipra_ring
  have payload := congrPairT (.eqRefl L) (congrPairT m.eqSymm m.eqSymm)
  have read := literal_row L D one i hd (le_refl one) inside
  have gcdOne := AnalyticNumberTheory.Order.gcd_eq_one_of_dvd
    (AnalyticNumberTheory.Order.gcd_pos_right (a := succ i) (Common.succ_pos (Γ := Δ) zero))
    (.orI₂ (.eqRefl one))
  have mask := eqb_of_eq gcdOne
  refine .andI ?_ ?_
  · rw [inst2_shiftBody]
    exact (congrInst2 (reflectedBody positiveBody) (.eqRefl i) payload).eqTrans
      (read.andE₁.eqTrans ((masked_at cofactorPositive one D i).eqTrans
        ((congrMul (.eqRefl _) mask).eqTrans (Common.mul_one_right _))))
  · rw [inst2_shiftBody]
    exact (congrInst2 (reflectedBody negativeBody) (.eqRefl i) payload).eqTrans
      (read.andE₂.eqTrans ((masked_at cofactorNegative one D i).eqTrans
        ((congrMul (.eqRefl _) mask).eqTrans (Common.mul_one_right _))))

private theorem coefficients_bounded (b e : PTm n) :
    Γ ⊢[PRAAx] le (coefficient positiveMobius b e) one ⋏ le (coefficient negativeMobius b e) one := by
  let N := succ b
  have mu := mu_parts_sum (Γ := Γ) N e
  have sum := le_congr mu.eqSymm (.eqRefl _) (Common.eqb_le_one _ _)
  have pos : Γ ⊢[PRAAx] le (inst2 positiveMobius e N) one := by
    have bnd := le_trans (le_add_right (muP N e) (muN N e)) sum
    simpa [inst2, positiveMobius] using bnd
  have neg : Γ ⊢[PRAAx] le (inst2 negativeMobius e N) one := by
    have bnd := le_trans (le_add_left (muN N e) (muP N e)) sum
    simpa [inst2, negativeMobius] using bnd
  have bits := Common.mul_le_mul (Common.sg_le_one (Γ := Γ) e) (Common.eqb_le_one (rem b e) zero)
  exact .andI (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul bits pos))
    (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul bits neg))

private theorem absd_of_unit_parts {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le a one) (hb : Γ ⊢[PRAAx] le b one) : Γ ⊢[PRAAx] le (absd a b) one :=
  absd_le (le_trans ha (le_add_left one b)) (le_trans hb (le_add_left one a))

private def positiveColumn : PTm 2 :=
  addBody (divisorColumn positiveMobius cofactorPositive) (divisorColumn negativeMobius cofactorNegative)

private def negativeColumn : PTm 2 :=
  addBody (divisorColumn positiveMobius cofactorNegative) (divisorColumn negativeMobius cofactorPositive)

private theorem column_bound (X d b e R : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (free : Γ ⊢[PRAAx] squarefree d)
    (bounded : Γ ⊢[PRAAx] le
      (absd (cofactorPrefix cofactorPositive (quo X e) d) (cofactorPrefix cofactorNegative (quo X e) d)) R) :
    Γ ⊢[PRAAx] le (inst2 (adB positiveColumn negativeColumn) e (pairT X (pairT b d))) R := by
  let P := cofactorPrefix cofactorPositive (quo X e) d
  let N := cofactorPrefix cofactorNegative (quo X e) d
  let a := positive d e
  let c := negative d e
  let p := coefficient positiveMobius b e
  let q := coefficient negativeMobius b e
  have plus := reflected_column_parts positiveMobius X b d e he odd free
  have minus := reflected_column_parts negativeMobius X b d e he odd free
  have pos : Γ ⊢[PRAAx] inst2 positiveColumn e (pairT X (pairT b d)) ≐ p*(a*P+c*N)+q*(a*N+c*P) := by
    rw [positiveColumn, inst2_addBody]
    exact congrAdd plus.andE₁ minus.andE₂
  have neg : Γ ⊢[PRAAx] inst2 negativeColumn e (pairT X (pairT b d)) ≐ p*(a*N+c*P)+q*(a*P+c*N) := by
    rw [negativeColumn, inst2_addBody]
    exact congrAdd plus.andE₂ minus.andE₁
  have unitChar := parts_bounded (Γ := Γ) d e
  have unitMu := coefficients_bounded (Γ := Γ) b e
  have char := le_trans (absd_mul_le a c P N)
    (Common.mul_le_mul (absd_of_unit_parts unitChar.andE₁ unitChar.andE₂) bounded)
  have weighted := le_trans (absd_mul_le p q (a*P+c*N) (a*N+c*P))
    (Common.mul_le_mul (absd_of_unit_parts unitMu.andE₁ unitMu.andE₂) char)
  rw [inst2_adB]
  exact le_congr (absd_congr pos.eqSymm neg.eqSymm) (by ipra_ring) weighted

private theorem zero_column (X d b : PTm n) :
    Γ ⊢[PRAAx] inst2 (adB positiveColumn negativeColumn) zero (pairT X (pairT b d)) ≐ zero := by
  have vanish (s f : PTm 2) : Γ ⊢[PRAAx] inst2 (divisorColumn s f) zero (pairT X (pairT b d)) ≐ zero := by
    have coeff : Γ ⊢[PRAAx] coefficient s b zero ≐ zero :=
      mul_eq_zero_of_left (mul_eq_zero_of_left sg_zero)
    exact (divisor_column_at s f X b d zero).eqTrans (mul_eq_zero_of_left coeff)
  rw [inst2_adB, positiveColumn, negativeColumn, inst2_addBody, inst2_addBody]
  exact (absd_congr ((congrAdd (vanish _ _) (vanish _ _)).eqTrans (zero_add _))
    ((congrAdd (vanish _ _) (vanish _ _)).eqTrans (zero_add _))).eqTrans
    (ga_absd_zero zero)

def cofactorCap (d R : PTm n) : Fm PTm n :=
  .all (le (absd (reflectedPositive (var 0) (Syn.shift d)) (reflectedNegative (var 0) (Syn.shift d))) (Syn.shift R))

ipra_subst cofactorCap [subst_reflectedPositive, subst_reflectedNegative, Syn.subst_shift, Syn.shift_subst]

private theorem cofactor_at (d R Q : PTm n) (bound : Γ ⊢[PRAAx] cofactorCap d R) :
    Γ ⊢[PRAAx] le (absd (reflectedPositive Q d) (reflectedNegative Q d)) R := by
  simpa only [cofactorCap, subst_le, PTm.subst_add, PTm.subst_monus,
    subst_reflectedPositive, subst_reflectedNegative, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using bound.allE Q

/-- A bound (R) for every reflected prefix at (d) gives the exact
uniform factor (bR) at (d b^2). -/
theorem imprimitive_bound (X d b R : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (free : Γ ⊢[PRAAx] squarefree d)
    (bound : Γ ⊢[PRAAx] cofactorCap d R) :
    let m := d*(b*b)
    Γ ⊢[PRAAx] le (absd (reflectedPositive X m) (reflectedNegative X m)) (b*R) := by
  intro m
  let x := pairT X (pairT b d)
  let P := ap2 (sumF positiveColumn) (succ b) x
  let N := ap2 (sumF negativeColumn) (succ b) x
  let A := reflectedPositive X m
  let B := reflectedNegative X m
  have pos : Γ ⊢[PRAAx] P ≐ divisorPrefix positiveMobius cofactorPositive X b d +
      divisorPrefix negativeMobius cofactorNegative X b d := sum_add _ _ _ _
  have neg : Γ ⊢[PRAAx] N ≐ divisorPrefix negativeMobius cofactorPositive X b d +
      divisorPrefix positiveMobius cofactorNegative X b d := by
    exact (sum_add (Γ := Γ) _ _ _ _).eqTrans (add_comm _ _)
  have exactBalance : Γ ⊢[PRAAx] A+N ≐ B+P :=
    (congrAdd (.eqRefl A) neg).eqTrans
      ((literal_prefix_expansion X d b hd hb).eqTrans (congrAdd (.eqRefl B) pos.eqSymm))
  have magnitude := (absd_shift_eq (Γ := Γ) A B N).eqSymm.eqTrans
    ((absd_congr exactBalance (.eqRefl (B+N))).eqTrans
      ((absd_congr (add_comm B P) (add_comm B N)).eqTrans (absd_shift_eq P N B)))
  let charge := adB positiveColumn negativeColumn
  have cut := (sum_shift (Γ := Γ) charge b x).eqTrans
    ((congrAdd (zero_column X d b) (.eqRefl _)).eqTrans (zero_add _))
  have each := sum_le_uniform_bound (shiftBody charge) (N := b) (x := x) (L := R) (by
    ipra_enter [inside] with [hd, odd, free, bound] using [x, subst_cofactorCap, Mobius.sq, subst_ap2]
    rw [inst2_shiftBody]
    let i : PTm (n+1) := var 0
    let L := Syn.shift X
    let D := Syn.shift d
    let B' := Syn.shift b
    let E := succ i
    let Q := quo L E
    have read := cofactor_reflection D Q hd
    have cap := le_congr (absd_congr read.andE₁ read.andE₂) (.eqRefl _) (cofactor_at D _ Q bound)
    exact column_bound L D B' E _ (Common.one_le_succ i) odd free cap)
  exact le_trans (le_congr magnitude.eqSymm cut (absd_sum _ _ _ _)) each

#print axioms imprimitive_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitiveBound
