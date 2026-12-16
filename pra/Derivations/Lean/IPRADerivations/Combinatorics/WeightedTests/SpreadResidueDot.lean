import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueTranslation
import IPRADerivations.Core.SumLemmas

/-! # Coordinate pairing for packed residue vectors

The dot product is an ordinary natural sum. Coordinate addition and
scalar multiplication act linearly after reduction modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (rem_sum_add rem_sum_congr rem_mul_congr rem_rem')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productDigit : PTm 2 :=
  let q := fstT (var 1)
  let xy := sndT (var 1)
  digit q (fstT xy) (var 0) * digit q (sndT xy) (var 0)

def dot (q k x y : PTm n) := ap2 (sumF productDigit) k (pairT q (pairT x y))

ipra_subst dot

theorem product_at (q x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 productDigit i (pairT q (pairT x y)) ≐ digit q x i * digit q y i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT q (pairT x y)] productDigit ≐ _
  simp only [productDigit,PTm.subst_mul,subst_digit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_digit]

theorem dot_comm (q k x y : PTm n) :
    Γ ⊢[PRAAx] dot q k x y ≐ dot q k y x := by
  unfold dot
  apply sum_congr_bounded
  ipra_enter [_hi]
  exact (product_at _ _ _ _).eqTrans ((mul_comm _ _).eqTrans (product_at _ _ _ _).eqSymm)

theorem dot_plus (k x y v : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (dot q k (plusVec q k x y) v) q ≐ rem (dot q k x v + dot q k y v) q := by
  unfold dot
  refine rem_sum_add _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_plusVec]
  ipra_rw [product_at,product_at,product_at,plusVec_at _ _ hq hi] using [subst_digit,subst_plusVec]
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (rem_rem' _ pos) (.eqRefl _)).eqTrans
    (congrAp2 remF (add_mul _ _ _) (.eqRefl _))

private def multiple : PTm 2 :=
  fstT (var 1) * inst2 productDigit (var 0) (sndT (var 1))

private theorem multiple_at (a i z : PTm n) :
    Γ ⊢[PRAAx] inst2 multiple i (pairT a z) ≐ a * inst2 productDigit i z := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT a z] multiple ≐ _
  simp only [multiple,PTm.subst_mul,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (fst_pair _ _) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem dot_scaled (k x a v : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (dot q k (scaled q k x a) v) q ≐ rem (a * dot q k x v) q := by
  let z := pairT q (pairT x v)
  have e : Γ ⊢[PRAAx] ap2 (sumF multiple) k (pairT a z) ≐ a * dot q k x v := by
    refine sum_scale_bounded multiple productDigit k a z (pairT a z) ?_
    ipra_enter [_hi]
    exact multiple_at _ _ _
  refine Prf.eqTrans ?_ (congrAp2 remF e (.eqRefl _))
  unfold dot z
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hq) ?_
  ipra_enter [hi] with [hq] using [subst_scaled]
  ipra_rw [multiple_at,product_at,product_at,scaled_at _ _ hq hi] using [subst_digit,subst_scaled]
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (rem_rem' _ pos) (.eqRefl _)).eqTrans
    (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))

#print axioms dot_comm
#print axioms dot_plus
#print axioms dot_scaled

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
