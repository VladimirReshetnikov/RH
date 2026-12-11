import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiCoprimeMobius
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiPositiveMultiplePrefix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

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
open LeanProofs.IPRA.Signum (sg_zero)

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
  ipra_eval [maskedBody]
  ipra_congr! with [congrInst2 f (.eqRefl (succ i)) (snd_pair (Γ := Γ) b x)]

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
  ipra_eval [divisorColumn]

private theorem column_factor (s f : PTm 2) (X b x e : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (rectangle s f)) e (pairT X (pairT b x)) ≐
      inst2 (divisorColumn s f) e (pairT X (pairT b x)) := by
  have scaled : Γ ⊢[PRAAx] ap2 (sumF (colB (rectangle s f))) X (pairT e (pairT b x)) ≐
      coefficient s b e*ap2 (sumF (maskedPositive f)) X (pairT e x) := by
    refine sum_scale_bounded _ _ X (coefficient s b e) (pairT e x) (pairT e (pairT b x)) ?_
    ipra_enter [inside] using [subst_coefficient]
    rw [inst2_colB]
    ipra_rw [fst_pair, snd_pair, rectangle_at, divisor_at, masked_positive_at]
    ipra_ring
  ipra_rw [pB_at, scaled, divisor_column_at]
  ipra_rcases (zero_or_succ e) as zeroIndex | positiveIndex
  · unfold coefficient
    ipra_rw [zeroIndex, sg_zero]
    ipra_ring
  · ipra_rw [multiple_prefix_sum f X e x (Common.one_le_of_pos positiveIndex)]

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
      ipra_rw [row_factor, row_factor, masked_at,
        mask_expansion (Syn.shift b) (succ (var 0)) hb (Common.one_le_succ (var 0))]
      dsimp only [Syn.shift]
      ipra_ring)
  ipra_rw [← columns negativeMobius f X b x, ← columns positiveMobius f X b x]
  exact pointwise.eqSymm

/-- The exact signed identity over the original positive and negative rows. -/
theorem signed_prefix_expansion (f g : PTm 2) (X b x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] maskedPrefix f X b x +
      (divisorPrefix negativeMobius f X b x + divisorPrefix positiveMobius g X b x) ≐
    maskedPrefix g X b x +
      (divisorPrefix positiveMobius f X b x + divisorPrefix negativeMobius g X b x) := by
  ipra_lc natEq (prefix_expansion f X b x hb) - natEq (prefix_expansion g X b x hb)

#print axioms signed_prefix_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiImprimitivePrefix
