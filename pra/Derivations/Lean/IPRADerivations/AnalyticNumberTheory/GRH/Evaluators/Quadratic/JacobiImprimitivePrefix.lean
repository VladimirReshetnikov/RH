import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiCoprimeMobius
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiPositiveMultiplePrefix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda

/-! Exact finite signed summation for the coprimality mask of an
imprimitive Jacobi prefix, before evaluating its individual weights. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitivePrefix

open_ipra exports
open JacobiCoprimeMobius
  (positiveMobius negativeMobius coefficient subst_coefficient divisorBody divisor_at mask_expansion)
open JacobiPositiveMultiplePrefix
  (maskedPositive positiveMultiples masked_positive_at multiple_prefix_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (sum_add2)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A positive input of the original prefix, kept when coprime to (b). -/
def maskedBody (f : PTm 2) : PTm 2 :=
  let i := succ (var 0)
  let b := fstT (var 1)
  let x := sndT (var 1)
  inst2 f i x*eqb (gcd i b) one

def maskedPrefix (f : PTm 2) (X b x : PTm n) : PTm n :=
  ap2 (sumF (maskedBody f)) X (pairT b x)

/-- A divisor coefficient times the prefix read on its positive multiples. -/
def divisorColumn (s f : PTm 2) : PTm 2 :=
  let e := var 0
  let X := fstT (var 1)
  let b := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  coefficient s b e*ap2 (sumF (positiveMultiples f)) (quo X e) (pairT e x)

def divisorPrefix (s f : PTm 2) (X b x : PTm n) : PTm n :=
  ap2 (sumF (divisorColumn s f)) (succ b) (pairT X (pairT b x))

private def rectangle (s f : PTm 2) : PTm 3 :=
  let v := succ (var 0)
  let e := var 1
  let b := fstT (var 2)
  let x := sndT (var 2)
  inst2 f v x*inst2 (divisorBody s) e (pairT b v)

theorem masked_at (f : PTm 2) (b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBody f) i (pairT b x) ≐
      inst2 f (succ i) x*eqb (gcd (succ i) b) one := by
  have g : Γ ⊢[PRAAx] gcd (succ i) (fstT (pairT b x)) ≐ gcd (succ i) b := by
    have read := congrInst2 (gcd (var 0) (var 1)) (.eqRefl (succ i)) (fst_pair (Γ := Γ) b x)
    simpa only [inst2, gcd, subst_ex2, PTm.subst_succ, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] using read
  have read := congrInst2 f (.eqRefl (succ i)) (snd_pair (Γ := Γ) b x)
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT b x] (maskedBody f) ≐ _
  simpa only [maskedBody, subst_inst2, subst_fstT, subst_sndT, subst_eqb, gcd,
    subst_ex2, PTm.subst_succ, PTm.subst_zero, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using congrMul read (Common.congrEqb g (.eqRefl one))

private theorem rectangle_at (s f : PTm 2) (b x i e : PTm n) :
    Γ ⊢[PRAAx] inst3 (rectangle s f) i e (pairT b x) ≐
      inst2 f (succ i) x*inst2 (divisorBody s) e (pairT b (succ i)) := by
  have read := congrInst2 f (.eqRefl (succ i)) (snd_pair (Γ := Γ) b x)
  have weight := congrInst2 (divisorBody s) (.eqRefl e) (congrPairT (fst_pair (Γ := Γ) b x) (.eqRefl (succ i)))
  simpa only [inst3, rectangle, subst_inst2, subst_fstT, subst_sndT, subst_pairT,
    PTm.subst_succ, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using congrMul read weight

private theorem row_factor (s f : PTm 2) (b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (rectangle s f)) i (pairT (succ b) (pairT b x)) ≐
      inst2 f (succ i) x*ap2 (sumF (divisorBody s)) (succ b) (pairT b (succ i)) := by
  refine (oB_at (rectangle s f) i (succ b) (pairT b x)).eqTrans
    (sum_scale_bounded (rowB (rectangle s f)) (divisorBody s) (succ b)
      (inst2 f (succ i) x) (pairT b (succ i)) (pairT i (pairT b x)) ?_)
  ipra_enter [he] using [subst_inst2]
  rw [inst2_rowB]
  exact (congrInst3 (rectangle s f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (rectangle_at s f _ _ _ _)

theorem divisor_column_at (s f : PTm 2) (X b x e : PTm n) :
    Γ ⊢[PRAAx] inst2 (divisorColumn s f) e (pairT X (pairT b x)) ≐
      coefficient s b e*ap2 (sumF (positiveMultiples f)) (quo X e) (pairT e x) := by
  let p := pairT X (pairT b x)
  have payload := snd_pair (Γ := Γ) X (pairT b x)
  have hb := (congrFst payload).eqTrans (fst_pair b x)
  have hx := (congrSnd payload).eqTrans (snd_pair b x)
  have hX := fst_pair (Γ := Γ) X (pairT b x)
  have coeff : Γ ⊢[PRAAx] coefficient s (fstT (sndT p)) e ≐ coefficient s b e := by
    have read := congrInst2 (coefficient s (var 0) (var 1)) hb (.eqRefl e)
    simpa only [inst2, subst_coefficient, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using read
  have read := congrAp2 (sumF (positiveMultiples f))
    (congrAp2 quoF hX (.eqRefl e)) (congrPairT (.eqRefl e) hx)
  change Γ ⊢[PRAAx] Syn.subst ![e, p] (divisorColumn s f) ≐ _
  simpa only [divisorColumn, subst_coefficient, subst_fstT, subst_sndT, subst_pairT, subst_ap2,
    PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using congrMul coeff read

private theorem column_factor (s f : PTm 2) (X b x e : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (rectangle s f)) e (pairT X (pairT b x)) ≐
      inst2 (divisorColumn s f) e (pairT X (pairT b x)) := by
  have pref := pB_at (Γ := Γ) (rectangle s f) e X (pairT b x)
  have scaled : Γ ⊢[PRAAx] ap2 (sumF (colB (rectangle s f))) X (pairT e (pairT b x)) ≐
      coefficient s b e*ap2 (sumF (maskedPositive f)) X (pairT e x) := by
    refine sum_scale_bounded _ _ X (coefficient s b e) (pairT e x) (pairT e (pairT b x)) ?_
    ipra_enter [inside] using [subst_coefficient]
    let i : PTm (n+1) := var 0
    let B := Syn.shift b
    let E := Syn.shift e
    let y := Syn.shift x
    let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
    rw [inst2_colB]
    have cell := (congrInst3 (rectangle s f) (.eqRefl i) (fst_pair (Γ := Δ) E (pairT B y)) (snd_pair E (pairT B y))).eqTrans
      (rectangle_at s f B y i E)
    have factor := divisor_at (Γ := Δ) s B (succ i) E
    have read := masked_positive_at (Γ := Δ) f E y i
    exact cell.eqTrans ((congrMul (.eqRefl _) factor).eqTrans
      ((by ipra_ring : Δ ⊢[PRAAx] inst2 f (succ i) y*(coefficient s B E*eqb (rem (succ i) E) zero) ≐
        coefficient s B E*(eqb (rem (succ i) E) zero*inst2 f (succ i) y)).eqTrans
        (congrMul (.eqRefl _) read.eqSymm)))
  refine pref.eqTrans (scaled.eqTrans (.eqTrans ?_ (divisor_column_at s f X b x e).eqSymm))
  ipra_cases (zero_or_succ e) as [zeroIndex, positiveIndex]
  · have sz := (Common.congrSg zeroIndex).eqTrans sg_zero
    have vanish : (e ≐ zero) :: Γ ⊢[PRAAx] coefficient s b e ≐ zero :=
      mul_eq_zero_of_left (mul_eq_zero_of_left sz)
    exact (mul_eq_zero_of_left vanish).eqTrans (mul_eq_zero_of_left vanish).eqSymm
  · exact congrMul (.eqRefl _) (multiple_prefix_sum f X e x (Common.one_le_of_pos positiveIndex))

private theorem columns (s f : PTm 2) (X b x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (rectangle s f))) X (pairT (succ b) (pairT b x)) ≐
      divisorPrefix s f X b x := by
  refine (fubini (rectangle s f) X (succ b) (pairT b x)).eqTrans
    (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [within]
  exact column_factor s f _ _ _ _

/-- Distribute the coprimality mask in a whole natural-valued prefix
and transpose the finite sum to the columns of positive multiples. -/
theorem prefix_expansion (f : PTm 2) (X b x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] maskedPrefix f X b x + divisorPrefix negativeMobius f X b x ≐
      divisorPrefix positiveMobius f X b x := by
  have pointwise := sum_add2 (maskedBody f) (oB (rectangle negativeMobius f)) (oB (rectangle positiveMobius f))
    (K := X) (x := pairT b x) (x' := pairT (succ b) (pairT b x)) (z := pairT (succ b) (pairT b x)) (by
      ipra_enter [inside] with [hb]
      let i : PTm (n+1) := var 0
      let B := Syn.shift b
      let y := Syn.shift x
      let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
      have posRow := row_factor (Γ := Δ) positiveMobius f B y i
      have negRow := row_factor (Γ := Δ) negativeMobius f B y i
      have read := masked_at (Γ := Δ) f B y i
      have mask := mask_expansion B (succ i) hb (Common.one_le_succ i)
      exact posRow.eqTrans ((congrMul (.eqRefl _) mask).eqTrans
        ((mul_add _ _ _).eqTrans ((add_comm _ _).eqTrans (congrAdd read.eqSymm negRow.eqSymm)))))
  exact (congrAdd (.eqRefl _) (columns negativeMobius f X b x).eqSymm).eqTrans
    (pointwise.eqSymm.eqTrans (columns positiveMobius f X b x))

/-- The exact signed identity over the original positive and negative rows. -/
theorem signed_prefix_expansion (f g : PTm 2) (X b x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] maskedPrefix f X b x +
      (divisorPrefix negativeMobius f X b x + divisorPrefix positiveMobius g X b x) ≐
    maskedPrefix g X b x +
      (divisorPrefix positiveMobius f X b x + divisorPrefix negativeMobius g X b x) := by
  ipra_lc natEq (prefix_expansion f X b x hb) - natEq (prefix_expansion g X b x hb)

#print axioms signed_prefix_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitivePrefix
