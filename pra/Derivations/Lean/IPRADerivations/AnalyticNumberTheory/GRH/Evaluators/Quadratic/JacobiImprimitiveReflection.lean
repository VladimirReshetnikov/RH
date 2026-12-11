import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiImprimitivePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterReflection

/-! Connect the exact signed Möbius prefix expansion to the literal
reflected Jacobi evaluator at an imprimitive modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitiveReflection

open_ipra exports
open JacobiCharacter (positive negative subst_positive subst_negative remainder_parts congr_argument square_factor_parts)
open JacobiCoprimeMobius (positiveMobius negativeMobius)
open JacobiImprimitivePrefix (maskedBody masked_at maskedPrefix divisorPrefix signed_prefix_expansion)
open DyadicCharacterReflection (reflectedBody reflected_at)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (sum_congr_pair)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_dvd' gcd_greatest' dvd_le' dvd_mul' dvd_sub')

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

abbrev positiveBody : PTm 2 := positive (var 1) (var 0)
abbrev negativeBody : PTm 2 := negative (var 1) (var 0)

/-- Evaluate the negative argument at the squarefree cofactor without
introducing a second cutoff-dependent reflection. -/
abbrev cofactorPositive : PTm 2 := positive (var 1) (pred (var 1)*var 0)
abbrev cofactorNegative : PTm 2 := negative (var 1) (pred (var 1)*var 0)

def reflectedPositive (X m : PTm n) : PTm n :=
  ap2 (sumF (reflectedBody positiveBody)) X (pairT X (pairT m m))

def reflectedNegative (X m : PTm n) : PTm n :=
  ap2 (sumF (reflectedBody negativeBody)) X (pairT X (pairT m m))

private theorem gcd_le_of_complement (w v b t : PTm n)
    (hw : Γ ⊢[PRAAx] le one w) (hv : Γ ⊢[PRAAx] le one v)
    (eq : Γ ⊢[PRAAx] w+v ≐ b*t) : Γ ⊢[PRAAx] le (gcd v b) (gcd w b) := by
  have vPos := Common.pos_of_one_le hv
  have wPos := Common.pos_of_one_le hw
  have good := gcd_pos (B := b) vPos
  have both := gcd_dvd' (b := b) vPos
  have total := dvd_congr eq.eqSymm (dvd_mul' good t both.andE₂)
  have extra := dvd_sub' good total both.andE₁
  exact dvd_le' good (gcd_greatest' good extra both.andE₂) (gcd_pos (B := b) wPos)

private theorem gcd_complement (w v b t : PTm n)
    (hw : Γ ⊢[PRAAx] le one w) (hv : Γ ⊢[PRAAx] le one v)
    (eq : Γ ⊢[PRAAx] w+v ≐ b*t) : Γ ⊢[PRAAx] gcd w b ≐ gcd v b :=
  le_antisymm (gcd_le_of_complement v w b t hv hw ((add_comm v w).eqTrans eq))
    (gcd_le_of_complement w v b t hw hv eq)

/-- A positive modulus reads any representative of −v by (d−1)v. -/
theorem negative_argument (d w v t : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (eq : Γ ⊢[PRAAx] w+v ≐ d*t) :
    Γ ⊢[PRAAx] rem w d ≐ rem (pred d*v) d := by
  have balanced : Γ ⊢[PRAAx] w+d*v ≐ pred d*v+d*t := by
    ipra_lc natEq eq + 𝔞 v*natEq hd
  exact (rem_add_mul' hd).eqSymm.eqTrans
    ((congrAp2 remF balanced (.eqRefl d)).eqTrans (rem_add_mul' hd))

theorem cofactor_positive_at (d v : PTm n) :
    inst2 cofactorPositive v d = positive d (pred d*v) := by
  simp only [inst2, cofactorPositive, subst_positive, PTm.subst_pred, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem cofactor_negative_at (d v : PTm n) :
    inst2 cofactorNegative v d = negative d (pred d*v) := by
  simp only [inst2, cofactorNegative, subst_negative, PTm.subst_pred, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Each literal reflected entry has the squarefree character value
times the original coprimality mask. -/
theorem literal_row (X d b i : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i X) :
    let m := d*(b*b)
    let p := pairT X (pairT m m)
    Γ ⊢[PRAAx] (inst2 (reflectedBody positiveBody) i p ≐ inst2 (maskedBody cofactorPositive) i (pairT b d)) ⋏
      (inst2 (reflectedBody negativeBody) i p ≐ inst2 (maskedBody cofactorNegative) i (pairT b d)) := by
  intro m p
  let v := succ i
  let U := m*succ X
  let w := monus U v
  have dm := Common.pos_of_one_le hd
  have bm := Common.pos_of_one_le hb
  have hm := Common.one_le_mul d (b*b) hd (Common.one_le_mul b b hb hb)
  have mm := Common.pos_of_one_le hm
  have hv := Common.one_le_succ (Γ := Γ) i
  have margin := le_congr (one_mul (succ X)) (.eqRefl _) (mul_le_mul_right (succ X) hm)
  have inside : Γ ⊢[PRAAx] lt v U := lt_of_lt_of_le (Order.succ_le_succ hi) margin
  have hw := Common.one_le_monus_of_lt v U inside
  have total : Γ ⊢[PRAAx] w+v ≐ U :=
    (add_comm w v).eqTrans (eq_add_of_le (le_of_lt inside)).eqSymm
  have periodD : Γ ⊢[PRAAx] w+v ≐ d*(b*b*succ X) := total.eqTrans (mul_assoc _ _ _)
  have periodB : Γ ⊢[PRAAx] w+v ≐ b*(d*b*succ X) := total.eqTrans (by dsimp only [U, m]; ipra_ring)
  have gcdRead := Common.congrEqb (gcd_complement w v b (d*b*succ X) hw hv periodB) (.eqRefl one)
  have residue := negative_argument d w v (b*b*succ X) dm periodD
  have readCharacter := congr_argument dm residue
  have factor := square_factor_parts d b w dm bm
  have changeResidue := remainder_parts m w mm
  have posRead : Γ ⊢[PRAAx] inst2 (reflectedBody positiveBody) i p ≐ positive m (rem w m) := by
    simpa only [inst2, positiveBody, subst_positive, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      using (reflected_at (Γ := Γ) positiveBody X m m i)
  have negRead : Γ ⊢[PRAAx] inst2 (reflectedBody negativeBody) i p ≐ negative m (rem w m) := by
    simpa only [inst2, negativeBody, subst_negative, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      using (reflected_at (Γ := Γ) negativeBody X m m i)
  have posLast := masked_at (Γ := Γ) cofactorPositive b d i
  have negLast := masked_at (Γ := Γ) cofactorNegative b d i
  rw [cofactor_positive_at] at posLast
  rw [cofactor_negative_at] at negLast
  exact .andI (posRead.eqTrans (changeResidue.andE₁.eqTrans
    (factor.andE₁.eqTrans ((congrMul readCharacter.andE₁ gcdRead).eqTrans posLast.eqSymm))))
    (negRead.eqTrans (changeResidue.andE₂.eqTrans
      (factor.andE₂.eqTrans ((congrMul readCharacter.andE₂ gcdRead).eqTrans negLast.eqSymm))))

/-- The full reflected Jacobi prefix reduces to squarefree columns via
the signed Möbius divisor expansion. -/
theorem literal_prefix_expansion (X d b : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b) :
    let m := d*(b*b)
    Γ ⊢[PRAAx] reflectedPositive X m +
      (divisorPrefix negativeMobius cofactorPositive X b d + divisorPrefix positiveMobius cofactorNegative X b d) ≐
      reflectedNegative X m +
      (divisorPrefix positiveMobius cofactorPositive X b d + divisorPrefix negativeMobius cofactorNegative X b d) := by
  intro m
  have read := sum_congr_pair (Γ := Γ) (reflectedBody positiveBody) (reflectedBody negativeBody)
    (maskedBody cofactorPositive) (maskedBody cofactorNegative) X (pairT X (pairT m m)) (pairT b d) (by
      ipra_enter [inside] with [hd, hb] using [m]
      exact literal_row (Syn.shift X) (Syn.shift d) (Syn.shift b) (var 0) hd hb inside)
  exact (congrAdd read.andE₁ (.eqRefl _)).eqTrans
    ((signed_prefix_expansion cofactorPositive cofactorNegative X b d hb).eqTrans
      (congrAdd read.andE₂.eqSymm (.eqRefl _)))

#print axioms literal_prefix_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitiveReflection
