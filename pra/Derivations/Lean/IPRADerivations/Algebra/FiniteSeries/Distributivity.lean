import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Distributivity and weighted convolution -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_jet_add (q F N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 jetEntry i (jetAdd q F N A B) ≐
      coeffAdd q F (inst2 jetEntry i A) (inst2 jetEntry i B) :=
  (jet_entry _ _).eqTrans ((jet_add_at _ _ _ _ _ _ hi).eqTrans
    (sum_congr _ _ (jet_entry _ _).eqSymm (jet_entry _ _).eqSymm))

theorem jet_add_mul (q F R S N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAdd q F N A B) C ≐
      jetAdd q F N (jetMul q F R S N A C) (jetMul q F R S N B C) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetAdd,subst_jetAddData,subst_jetMul]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((jet_add_body _ _ _ _ _).eqTrans (sum_congr _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)
      (jet_mul_at _ _ _ _ _ _ _ _ hm))).eqSymm)
  refine cauchy_add _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hm] using [subst_jetAdd]
  exact read_jet_add _ _ _ _ _ _ (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm)

theorem jet_mul_add (q F R S N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetAdd q F N B C) ≐
      jetAdd q F N (jetMul q F R S N A B) (jetMul q F R S N A C) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetAdd,subst_jetAddData,subst_jetMul]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((jet_add_body _ _ _ _ _).eqTrans (sum_congr _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)
      (jet_mul_at _ _ _ _ _ _ _ _ hm))).eqSymm)
  unfold cauchy
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hm,hq] using [subst_crossData,subst_jetAdd]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (sum_congr _ _ (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm))
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (read_jet_add _ _ _ _ _ _ ?_)).eqTrans
    (mul_add_vec _ _ _ _ _ _ _ hq)
  exact lt_of_le_of_lt (Common.monus_le_self _ _) hm

theorem jet_scale_mul (q F R S N a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetScale q F N a A) B ≐ jetScale q F N a (jetMul q F R S N A B) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetScale,subst_jetScaleData,subst_jetMul]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqSymm
  refine cauchy_scale _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hm] using [subst_jetScale]
  have live := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  exact (jet_entry _ _).eqTrans ((jet_scale_at _ _ _ _ _ _ live).eqTrans
    (scalar_right_congr _ _ _ (jet_entry _ _).eqSymm))

def jetActionRow (q F R S N a X b A B C D i : PTm n) :=
  let mul := coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
  let scale := coeffScale (Syn.shift q) (Syn.shift F)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    scale (Syn.shift a) (mul (Syn.shift X) (scale (Syn.shift b)
      (mul (entry (Syn.shift A) (Syn.shift i)) (entry (Syn.shift B) (var 0))))) ≐
    mul (entry (Syn.shift C) (Syn.shift i)) (entry (Syn.shift D) (var 0)))
omit [Coefficients] in
ipra_subst jetActionRow [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_coeffScale,subst_coeffMul]

def jetActionPairs (q F R S N a X b A B C D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    jetActionRow (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
      (Syn.shift a) (Syn.shift X) (Syn.shift b) (Syn.shift A) (Syn.shift B) (Syn.shift C)
      (Syn.shift D) (var 0))
omit [Coefficients] in
ipra_subst jetActionPairs [Syn.subst_shift,Syn.shift_subst,subst_jetActionRow]

private theorem pair_at (q F R S N a X b A B C D i j : PTm n)
    (h : Γ ⊢[PRAAx] jetActionPairs q F R S N a X b A B C D)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffMul q F R S X (coeffScale q F b
      (coeffMul q F R S (entry A i) (entry B j)))) ≐ coeffMul q F R S (entry C i) (entry D j) := by
  have row : Γ ⊢[PRAAx] jetActionRow q F R S N a X b A B C D i := by
    ipra_elim h at i with [hi] using [jetActionPairs,subst_jetActionRow]
  ipra_elim row at j with [hj] using [jetActionRow,subst_coeffScale,subst_coeffMul,subst_entry]

private theorem combine (q F R S a X b V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffMul q F R S X (coeffScale q F b V)) ≐
      coeffScale q F (a*b) (coeffMul q F R S X V) :=
  (scalar_right_congr _ _ _ (coeff_scalar_right _ _ _ _ _ _ _ hq hF)).eqTrans
    (scale_mul _ _ _ _ _ hq)

private theorem cross_entries (q F R S A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) i (crossData q F R S A B m) ≐
      coeffMul q F R S (entry A i) (entry B (monus m i)) :=
  (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _))

private theorem cauchy_action (q F R S N a X b A B C D m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] jetActionPairs q F R S N a X b A B C D) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffMul q F R S X (coeffScale q F b
      (cauchy jetEntry jetEntry q F R S A B m))) ≐ cauchy jetEntry jetEntry q F R S C D m := by
  refine (combine _ _ _ _ _ _ _ _ hq hF).eqTrans (fold_action _ _ _ _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq,hF,h,hm] using [subst_crossData,subst_jetActionPairs]
  ipra_scope i sh Δ shifting [q,F,R,S,m]
  have first := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have last := lt_of_le_of_lt (Common.monus_le_self m' i) hm
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (cross_entries _ _ _ _ _ _ _ _))).eqTrans (Prf.eqTrans ?_ (cross_entries _ _ _ _ _ _ _ _).eqSymm)
  exact (combine _ _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans (pair_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ h first last)

theorem jet_mul_action (q F R S N a X b A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] jetActionPairs q F R S N a X b A B C D) :
    Γ ⊢[PRAAx] jetScale q F N a (jetAct q F R S N X (jetScale q F N b (jetMul q F R S N A B))) ≐
      jetMul q F R S N C D := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,h] using [subst_jetActionPairs,subst_jetScaleData,subst_jetAct,
    subst_jetScale,subst_jetMul,subst_productData]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [jet_act_at _ _ _ _ _ _ _ _ hm,jet_scale_at _ _ _ _ _ _ hm,
    jet_mul_at _ _ _ _ _ _ _ _ hm] using [subst_coeffScale,subst_coeffMul]
  exact cauchy_action _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF h hm

#print axioms jet_add_mul
#print axioms jet_mul_add
#print axioms jet_scale_mul
#print axioms jet_mul_action

end LeanProofs.IPRA.Algebra.FiniteSeries
