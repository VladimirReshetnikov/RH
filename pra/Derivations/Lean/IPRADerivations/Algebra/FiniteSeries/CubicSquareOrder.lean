import IPRADerivations.Algebra.FiniteSeries.PowerLeading
import IPRADerivations.Algebra.FiniteSeries.LowestRow
import IPRADerivations.Algebra.FiniteSeries.EvaluationInjective
import IPRADerivations.Algebra.FiniteSeries.ActionAdd

/-! # The first coordinate of a point of y² + a x y = x + x³ of high order

Let `(X, Z)` satisfy `Z² + A·X·Z = X + X³` (after reduction by the unit)
with `X(0) = 0`, and let `Z` vanish below `m ≥ 1`. Then `X` vanishes below
`2m` and its row `2m` is `Z_m²`. By induction over the rows: if `X`
vanishes below `j ≥ 1`, then `A·X·Z` vanishes below `j + m` and `X³` below
`3j`, so row `j` of the equation reads `Z²_j = X_j`. No inverse is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The reduced cubic relation `Z² + A·X·Z = X + X³`. -/
def cubicRelation (q F R S N A X Z : PTm n) : Fm PTm n :=
  let u := coeffUnit q F R S
  let mul := jetMul q F R S N
  jetAct q F R S N u (jetAdd q F N (mul Z Z) (mul (mul A X) Z)) ≐
    jetAct q F R S N u (jetAdd q F N X (mul X (mul X X)))
omit [Coefficients] in
ipra_subst cubicRelation [subst_jetAct,subst_jetAdd,subst_jetMul,subst_coeffUnit]

/-- One row of the cubic relation. -/
theorem cubic_row (q F R S N A X Z j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] cubicRelation q F R S N A X Z) (hj : Γ ⊢[PRAAx] lt j N) :
    let u := coeffUnit q F R S
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S u (entry (mul Z Z) j))
        (coeffMul q F R S u (entry (mul (mul A X) Z) j)) ≐
      coeffAdd q F (coeffMul q F R S u (entry X j)) (coeffMul q F R S u (entry (mul X (mul X X)) j)) := by
  intro u mul
  have e := entry_congr h (.eqRefl j)
  refine (mul_add_vec _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_add_at _ _ _ _ _ _ hj)).eqSymm.eqTrans ?_
  refine (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm.eqTrans (e.eqTrans ?_)
  refine (jet_act_at _ _ _ _ _ _ _ _ hj).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_add_at _ _ _ _ _ _ hj)).eqTrans
    (mul_add_vec _ _ _ _ _ _ _ hq)

/-- `j < j + m` for `m ≥ 1`. -/
theorem lt_self_add (j m : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx] lt j (j + m) :=
  le_congr (succ_eq_add_one j).eqSymm (.eqRefl _) (add_le_add₂ (le_refl j) hm)

/-- `u·(B + 0) = u·B`. -/
theorem unit_add_zero (q F R S B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffUnit q F R S) B)
      (coeffMul q F R S (coeffUnit q F R S) (coeffZero q F)) ≐
      coeffMul q F R S (coeffUnit q F R S) B :=
  (sum_congr _ _ (.eqRefl _) (empty_product _ _ _ _ _)).eqTrans (product_add_zero _ _ _ _ _ _ hq)

/-- A row of `X` below `2m` vanishes once `X` vanishes below it. -/
theorem cubic_row_zero (q F R S N A X Z m j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] cubicRelation q F R S N A X Z)
    (fixX : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) X ≐ X)
    (hZ : Γ ⊢[PRAAx] jetVanish q F N Z m) (hm1 : Γ ⊢[PRAAx] le one m)
    (hX : Γ ⊢[PRAAx] jetVanish q F N X j) (hj1 : Γ ⊢[PRAAx] le one j)
    (hj2 : Γ ⊢[PRAAx] lt j (m+m)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry X j ≐ coeffZero q F := by
  let mul := jetMul q F R S N
  let u := coeffUnit q F R S
  have A0 : Γ ⊢[PRAAx] jetVanish q F N A zero := by
    unfold jetVanish
    ipra_enter [_hi,h0] using [subst_entry,subst_coeffZero]
    exact lt_zero_absurd _ h0
  have zz := jet_vanish_at q F N (mul Z Z) (m+m) j
    (jet_vanish_mul q F R S N Z Z m m hZ hZ) hj hj2
  have axz := jet_vanish_at q F N (mul (mul A X) Z) ((zero + j) + m) j
    (jet_vanish_mul q F R S N (mul A X) Z (zero + j) m (jet_vanish_mul q F R S N A X zero j A0 hX) hZ) hj
    (lt_congr (.eqRefl _) (congrAdd (zero_add j).eqSymm (.eqRefl m)) (lt_self_add j m hm1))
  have xxx := jet_vanish_at q F N (mul X (mul X X)) (j + (j + j)) j
    (jet_vanish_mul q F R S N X (mul X X) j (j + j) hX (jet_vanish_mul q F R S N X X j j hX hX)) hj
    (lt_self_add j (j + j) (le_trans hj1 (le_add_right j j)))
  have row := cubic_row q F R S N A X Z j hq h hj
  have lhs : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S u (entry (mul Z Z) j))
      (coeffMul q F R S u (entry (mul (mul A X) Z) j)) ≐ coeffZero q F :=
    (sum_congr _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) zz).eqTrans (empty_product _ _ _ _ _))
      ((mul_pair_congr _ _ _ _ (.eqRefl _) axz).eqTrans (empty_product _ _ _ _ _))).eqTrans
      (empty_add_empty _ _)
  have rhs : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S u (entry X j))
      (coeffMul q F R S u (entry (mul X (mul X X)) j)) ≐ entry X j :=
    (sum_congr _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ (.eqRefl _) xxx)).eqTrans
      ((unit_add_zero _ _ _ _ _ hq).eqTrans
        ((jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm.eqTrans (entry_congr fixX (.eqRefl j))))
  exact rhs.eqSymm.eqTrans (row.eqSymm.eqTrans lhs)

/-- The first coordinate vanishes below `2m` and its row `2m` is `u·Z_m²`. -/
theorem cubic_square_order (q F R S N A X Z m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] cubicRelation q F R S N A X Z)
    (fixX : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) X ≐ X)
    (X0 : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F)
    (hZ : Γ ⊢[PRAAx] jetVanish q F N Z m) (hm1 : Γ ⊢[PRAAx] le one m)
    (h2m : Γ ⊢[PRAAx] lt (m+m) N) :
    Γ ⊢[PRAAx] jetVanish q F N X (m+m) ⋏
      entry X (m+m) ≐ coeffMul q F R S (coeffUnit q F R S) (coeffMul q F R S (entry Z m) (entry Z m)) := by
  let mul := jetMul q F R S N
  let u := coeffUnit q F R S
  have m2 : Γ ⊢[PRAAx] le one (m+m) := le_trans hm1 (le_add_right m m)
  have hM := Common.pos_of_one_le m2
  have through : Γ ⊢[PRAAx] sameThrough X (jetZero q F N) (pred (m+m)) := by
    refine same_through_induct _ _ _ ?_ ?_
    · exact X0.eqTrans (jet_zero_at _ _ _ _ (lt_of_le_of_lt (zero_le _) h2m)).eqSymm
    · ipra_enter [hi,hs] with [hq,h,fixX,hZ,hm1,h2m,hM] using [subst_sameThrough,subst_jetZero,
        subst_entry,subst_jetVanish,subst_cubicRelation,subst_jetAct,subst_coeffUnit,
        ConciseIPRA.PTm.subst_succ]
      ipra_scope i sh Δ shifting [q,F,R,S,N,A,X,Z,m]
      have hv := vanish_of_same_through _ _ _ _ _ hs
      have hj2 : Δ ⊢[PRAAx] lt (succ i) (m'+m') := lt_congr (.eqRefl _) hM.eqSymm (Common.succ_le_succ hi)
      have hj : Δ ⊢[PRAAx] lt (succ i) N' := lt_of_le_of_lt (le_of_lt hj2) h2m
      exact (cubic_row_zero q' F' R' S' N' A' X' Z' m' (succ i) hq h fixX hZ hm1 hv
        (Common.one_le_succ i) hj2 hj).eqTrans (jet_zero_at _ _ _ _ hj).eqSymm
  have hX := jet_vanish_mono _ _ _ _ _ _ (vanish_of_same_through _ _ _ _ _ through)
    (le_congr (.eqRefl _) hM (le_refl _))
  refine .andI hX ?_
  have A0 : Γ ⊢[PRAAx] jetVanish q F N A zero := by
    unfold jetVanish
    ipra_enter [_hi,h0] using [subst_entry,subst_coeffZero]
    exact lt_zero_absurd _ h0
  have zz := jet_mul_leading q F R S N Z Z m m hq hZ hZ h2m
  have axz := jet_vanish_at q F N (mul (mul A X) Z) ((zero + (m+m)) + m) (m+m)
    (jet_vanish_mul q F R S N (mul A X) Z (zero + (m+m)) m
      (jet_vanish_mul q F R S N A X zero (m+m) A0 hX) hZ) h2m
    (lt_congr (.eqRefl _) (congrAdd (zero_add _).eqSymm (.eqRefl m)) (lt_self_add _ m hm1))
  have xxx := jet_vanish_at q F N (mul X (mul X X)) ((m+m) + ((m+m) + (m+m))) (m+m)
    (jet_vanish_mul q F R S N X (mul X X) (m+m) ((m+m) + (m+m)) hX
      (jet_vanish_mul q F R S N X X (m+m) (m+m) hX hX)) h2m
    (lt_self_add _ _ (le_trans m2 (le_add_right _ _)))
  have row := cubic_row q F R S N A X Z (m+m) hq h h2m
  have lhs : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S u (entry (mul Z Z) (m+m)))
      (coeffMul q F R S u (entry (mul (mul A X) Z) (m+m))) ≐
      coeffMul q F R S u (coeffMul q F R S (entry Z m) (entry Z m)) :=
    (sum_congr _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) zz) (mul_pair_congr _ _ _ _ (.eqRefl _) axz)).eqTrans
      (unit_add_zero _ _ _ _ _ hq)
  have rhs : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S u (entry X (m+m)))
      (coeffMul q F R S u (entry (mul X (mul X X)) (m+m))) ≐ entry X (m+m) :=
    (sum_congr _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ (.eqRefl _) xxx)).eqTrans
      ((unit_add_zero _ _ _ _ _ hq).eqTrans
        ((jet_act_at _ _ _ _ _ _ _ _ h2m).eqSymm.eqTrans (entry_congr fixX (.eqRefl _))))
  exact rhs.eqSymm.eqTrans (row.eqSymm.eqTrans lhs)

#print axioms cubic_row_zero
#print axioms cubic_square_order

end LeanProofs.IPRA.Algebra.FiniteSeries
