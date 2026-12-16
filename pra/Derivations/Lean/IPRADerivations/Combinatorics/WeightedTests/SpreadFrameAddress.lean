import IPRADerivations.Combinatorics.WeightedTests.SpreadImageProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadReciprocalTransport

/-! # Bounding a fiber by a label and two frame indices

A list of R·U² entries covers each relevant fiber. Repeated entries
and entries outside the source range do not affect the upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open Listing (image box subst_box image_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers
  (count subst_count column_at total at_most count_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p label back : PTm 2} {N M x y z j R U h i a b c : PTm n}

private def lastFrame (back : PTm 2) (U h z i a b : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift U) ⋏
    inst2 back (Syn.shift a) (pairT (Syn.shift b) (pairT (var 0) (pairT (Syn.shift h) (Syn.shift z)))) ≐
      Syn.shift i)

private def frames (back : PTm 2) (U h z i a : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift U) ⋏ lastFrame back (Syn.shift U) (Syn.shift h) (Syn.shift z)
    (Syn.shift i) (Syn.shift a) (var 0))

def address (back : PTm 2) (R U h z i : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift R) ⋏ frames back (Syn.shift U) (Syn.shift h) (Syn.shift z)
    (Syn.shift i) (var 0))

def addresses (p back : PTm 2) (N x z R U h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 p (var 0) (Syn.shift x) ≐ Syn.shift h) ⟶
    address back (Syn.shift R) (Syn.shift U) (Syn.shift h) (Syn.shift z) (var 0))

def triples (p label back : PTm 2) (N M x y z j R U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (inst2 label (var 0) (Syn.shift y) ≐ Syn.shift j) ⟶
    addresses p back (Syn.shift N) (Syn.shift x) (Syn.shift z) (Syn.shift R) (Syn.shift U) (var 0))

ipra_subst lastFrame [Syn.shift_subst,Syn.subst_shift]
ipra_subst frames [Syn.shift_subst,Syn.subst_shift]
ipra_subst address [Syn.shift_subst,Syn.subst_shift]
ipra_subst addresses [Syn.shift_subst,Syn.subst_shift]
ipra_subst triples [Syn.shift_subst,Syn.subst_shift]

theorem address_of_triple (ha : Γ ⊢[PRAAx] lt a R)
    (hb : Γ ⊢[PRAAx] lt b U) (hc : Γ ⊢[PRAAx] lt c U)
    (read : Γ ⊢[PRAAx] inst2 back a (pairT b (pairT c (pairT h z))) ≐ i) :
    Γ ⊢[PRAAx] address back R U h z i := by
  refine .exI a ?_
  simp only [Fm.subst_and,subst_lt,subst_frames,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  refine .andI ha (.exI b ?_)
  simp only [Fm.subst_and,subst_lt,subst_lastFrame,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  refine .andI hb (.exI c ?_)
  simp only [Fm.subst_and,Fm.subst_eq,subst_lt,subst_inst2,subst_pairT,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact .andI hc read

private theorem count_of_triple (ha : Γ ⊢[PRAAx] lt a R)
    (hb : Γ ⊢[PRAAx] lt b U) (hc : Γ ⊢[PRAAx] lt c U)
    (read : Γ ⊢[PRAAx] inst2 back a (pairT b (pairT c (pairT h z))) ≐ i) :
    Γ ⊢[PRAAx] le one (count (image back) (R*U*U) i (box U U (pairT h z))) := by
  have e := (image_at back a (pairT h z) hb hc).eqTrans read
  exact le_congr ((column_at _ _ _ _).eqTrans (eqb_of_eq e)) (.eqRefl _)
    (term_le_sum _ (pair_lt (pair_lt ha hb) hc))

theorem count_of_address (hit : Γ ⊢[PRAAx] address back R U h z i) :
    Γ ⊢[PRAAx] le one (count (image back) (R*U*U) i (box U U (pairT h z))) := by
  unfold address at hit
  ipra_rcases hit as ⟨u⟩ using [subst_count,subst_box,subst_pairT,subst_frames]
  have ha := u.andE₁
  have rows := u.andE₂
  unfold frames at rows
  ipra_rcases rows as ⟨v⟩ with [ha] using [subst_count,subst_box,subst_pairT,subst_lastFrame]
  have hb := v.andE₁
  have cols := v.andE₂
  unfold lastFrame at cols
  ipra_rcases cols as ⟨w⟩ with [ha,hb] using [subst_count,subst_box,subst_pairT,subst_inst2]
  exact count_of_triple ha hb w.andE₁ w.andE₂

theorem count_of_addresses (hits : Γ ⊢[PRAAx] addresses p back N x z R U h) :
    Γ ⊢[PRAAx] le (count p N h x) (R * (U * U)) := by
  refine le_trans ?_ (le_congr (.eqRefl _) (mul_assoc R U U)
    (at_most (image back) (R*U*U) N (box U U (pairT h z))))
  unfold count total
  ipra_sum_lin on N [hi] using [subst_box]
  refine le_congr (column_at _ _ _ _).eqSymm (count_at _ _ _ _).eqSymm ?_
  have hit := hits.allOpen.wk.impE hi
  ipra_rcases eq_or_ne (inst2 p (var 0) (Syn.shift x)) (Syn.shift h) as e | e with [hit]
  · exact le_congr (eqb_of_eq e).eqSymm (.eqRefl _) (count_of_address (hit.impE e))
  exact le_congr (eqb_of_ne e).eqSymm (.eqRefl _) (zero_le _)

theorem multiplicity_of_triples (tr : Γ ⊢[PRAAx] triples p label back N M x y z j R U) :
    Γ ⊢[PRAAx] multiplicity p label N M x y j (R * (U * U)) := by
  unfold multiplicity
  ipra_enter [hh,same] using [subst_count]
  exact count_of_addresses ((tr.allOpen.wk.wk.impE hh).impE same)

#print axioms address_of_triple
#print axioms multiplicity_of_triples

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
