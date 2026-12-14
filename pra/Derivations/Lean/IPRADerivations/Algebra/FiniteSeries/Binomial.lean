import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Combinatorics.BinomialIdentities

/-! # The binomial theorem for truncated series of internal length -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetPair (q F R S N A B i j : PTm n) :=
  jetMul q F R S N (jetPower q F R S N A i) (jetPower q F R S N B j)
omit [Coefficients] in
ipra_subst jetPair [subst_jetMul,subst_jetPower]

theorem jet_pair_first (q F R S N A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetPair q F R S N A B i j) A ≐
      jetPair q F R S N A B (succ i) j := by
  unfold jetPair
  ipra_rw [jet_power_succ] using [subst_jetMul]
  refine (jet_mul_assoc q F R S N _ _ _ hq hF hR).eqTrans
    (Prf.eqTrans ?_ (jet_mul_assoc q F R S N _ _ _ hq hF hR).eqSymm)
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ A (le_trans Common.one_le_two hq) hF)

theorem jet_pair_second (q F R S N A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetPair q F R S N A B i j) B ≐
      jetPair q F R S N A B i (succ j) := by
  unfold jetPair
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_power_succ _ _ _ _ _ _ _).eqSymm

theorem jet_pair_initial (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetPair q F R S N A B zero zero) ≐ jetUnit q F R S N := by
  unfold jetPair
  refine (jet_scale_congr q F N (.eqRefl _) ?_).eqTrans (jet_unit_one _ _ _ _ _ hq hF hR)
  exact (jet_mul_congr _ _ _ _ _ (jet_power_zero _ _ _ _ _ _) (jet_power_zero _ _ _ _ _ _)).eqTrans
    (jet_unit_square _ _ _ _ _ hq hF hR)

def jetCell (q F R S N A B m i : PTm n) :=
  jetScale q F N (binom m i) (jetPair q F R S N A B i (monus m i))
omit [Coefficients] in
ipra_subst jetCell [subst_jetScale,subst_jetPair,binom,bden,Analysis.Products.fact]

private theorem jet_pair_shift (q F R S N A B i : PTm n) {j k : PTm n} (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] jetPair q F R S N A B i j ≐ jetPair q F R S N A B i k := by
  ipra_rw [h] using [subst_jetPair]

theorem jet_pascal (q F R S N A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i m) :
    let c := jetCell q F R S N A B
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] c (succ m) (succ i) ≐ jetAdd q F N (mul (c m i) A) (mul (c m (succ i)) B) := by
  have pos := le_trans Common.one_le_two hq
  intro c mul
  let P := jetPair q F R S N A B
  let T := P (succ i) (monus m i)
  have left : Γ ⊢[PRAAx] mul (c m i) A ≐ jetScale q F N (binom m i) T :=
    (jet_scale_mul q F R S N _ _ _ pos).eqTrans
      (jet_scale_congr q F N (.eqRefl _) (jet_pair_first q F R S N A B _ _ hq hF hR))
  have right : Γ ⊢[PRAAx] mul (c m (succ i)) B ≐ jetScale q F N (binom m (succ i)) T :=
    (jet_scale_mul q F R S N _ _ _ pos).eqTrans
      (jet_scale_congr q F N (.eqRefl _) ((jet_pair_second q F R S N A B _ _ hq hF hR).eqTrans
        (jet_pair_shift q F R S N A B _ (Common.monus_succ_of_lt hi).eqSymm)))
  exact (jet_scale_congr q F N (pascal_at hi) (jet_pair_shift q F R S N A B _ (succ_monus_succ m i))).eqTrans
    ((jet_scale_add _ _ _ _ _ T pos).eqTrans (jet_add_congr _ _ _ left right).eqSymm)

theorem jet_pascal_first (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := jetCell q F R S N A B
    Γ ⊢[PRAAx] c (succ m) zero ≐ jetMul q F R S N (c m zero) B := by
  intro c
  have k := (binom_zero' (Γ := Γ) (succ m)).eqTrans (binom_zero' m).eqSymm
  have e := (monus_zero (Γ := Γ) (succ m)).eqTrans (congrSucc (monus_zero m).eqSymm)
  refine (jet_scale_congr q F N k (jet_pair_shift q F R S N A B zero e)).eqTrans ?_
  exact ((jet_scale_mul q F R S N _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (jet_scale_congr q F N (.eqRefl _) (jet_pair_second q F R S N A B _ _ hq hF hR))).eqSymm

theorem jet_pascal_last (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := jetCell q F R S N A B
    Γ ⊢[PRAAx] c (succ m) (succ m) ≐ jetMul q F R S N (c m m) A := by
  intro c
  have k := (binom_self' (Γ := Γ) (succ m)).eqTrans (binom_self' m).eqSymm
  refine (jet_scale_congr q F N k (jet_pair_shift q F R S N A B (succ m) (succ_monus_succ m m))).eqTrans ?_
  exact ((jet_scale_mul q F R S N _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (jet_scale_congr q F N (.eqRefl _) (jet_pair_first q F R S N A B _ _ hq hF hR))).eqSymm

def jetRowBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  jetCell (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT d) (sndT d) (var 0)

theorem jet_row_body (q F R S N A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetRowBody i (tripleData q F R S N A B m) ≐ jetCell q F R S N A B m i := by
  ipra_eval [jetRowBody,tripleData,subst_jetCell]

def jetRow (q F R S N A B m t : PTm n) :=
  jetSum jetRowBody q F N t (tripleData q F R S N A B m)
omit [Coefficients] in
ipra_subst jetRow [subst_jetSum,subst_tripleData]

theorem jet_row_succ (q F R S N A B m t : PTm n) :
    Γ ⊢[PRAAx] jetRow q F R S N A B m (succ t) ≐
      jetAdd q F N (jetRow q F R S N A B m t) (jetCell q F R S N A B m t) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans (jet_add_congr _ _ _ (.eqRefl _)
    (jet_row_body _ _ _ _ _ _ _ _ _))

theorem jet_row_one (q F R S N A B m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetRow q F R S N A B m one ≐ jetCell q F R S N A B m zero :=
  jet_sum_one _ _ _ _ _ _ _ hq (jet_row_body _ _ _ _ _ _ _ _ _)

private theorem rotate (q F N a b c d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let add := jetAdd q F N
    Γ ⊢[PRAAx] add (add a b) (add c d) ≐ add (add a (add b d)) c := by
  refine (jet_add_congr _ _ _ (.eqRefl _) (jet_add_comm q F N c d)).eqTrans ?_
  exact (jet_add_assoc _ _ _ _ _ _ hq).eqSymm.eqTrans
    (jet_add_congr _ _ _ (jet_add_assoc _ _ _ _ _ _ hq) (.eqRefl _))

/-- At a partial row the next multiplication leaves exactly one
unpaired term, the contribution of A from the last cell. -/
theorem jet_partial_row (q F R S N A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetRow q F R S N A B m (succ i)) (jetAdd q F N A B) ≐
      jetAdd q F N (jetRow q F R S N A B (succ m) (succ i))
        (jetMul q F R S N (jetCell q F R S N A B m i) A) := by
  ipra_induct_upto i using [subst_jetMul,subst_jetAdd,subst_jetRow,subst_jetCell]
  · have pos := le_trans Common.one_le_two hq
    refine (jet_mul_congr q F R S N (jet_row_one _ _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
    refine (jet_mul_add q F R S N _ _ _ pos).eqTrans ((jet_add_comm _ _ _ _ _).eqTrans ?_)
    exact jet_add_congr _ _ _ ((jet_pascal_first q F R S N A B m hq hF hR).eqSymm.eqTrans
      (jet_row_one _ _ _ _ _ _ _ _ pos).eqSymm) (.eqRefl _)
  · ipra_step [ih,hj] with [hq,hF,hR,hi] using [subst_jetMul,subst_jetAdd,subst_jetRow,subst_jetCell]
    ipra_scope j sh Δ shifting [q,F,R,S,N,A,B,m]
    have pos := le_trans Common.one_le_two hq
    have e := jet_pascal q' F' R' S' N' A' B' m' j hq hF hR (lt_of_lt_of_le hj hi)
    refine (jet_mul_congr q' F' R' S' N' (jet_row_succ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_add_mul q' F' R' S' N' _ _ _ pos).eqTrans ?_
    refine (jet_add_congr _ _ _ ih (jet_mul_add q' F' R' S' N' _ _ _ pos)).eqTrans ?_
    refine (rotate _ _ _ _ _ _ _ pos).eqTrans ?_
    exact jet_add_congr _ _ _ ((jet_add_congr _ _ _ (.eqRefl _) e.eqSymm).eqTrans
      (jet_row_succ _ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)

theorem jet_next_row (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetRow q F R S N A B m (succ m)) (jetAdd q F N A B) ≐
      jetRow q F R S N A B (succ m) (succ (succ m)) := by
  refine (jet_partial_row q F R S N A B m m hq hF hR (le_refl _)).eqTrans ?_
  exact (jet_add_congr _ _ _ (.eqRefl _) (jet_pascal_last q F R S N A B m hq hF hR).eqSymm).eqTrans
    (jet_row_succ _ _ _ _ _ _ _ _ _).eqSymm

theorem jet_binomial (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetAdd q F N A B) m ≐ jetRow q F R S N A B m (succ m) := by
  ipra_induct m using [subst_jetPower,subst_jetAdd,subst_jetRow]
  · refine (jet_power_zero _ _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
    refine (jet_row_one _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
    unfold jetCell
    ipra_rw [binom_zero',monus_zero] using [subst_jetScale,subst_jetPair]
    exact jet_pair_initial _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetAdd,subst_jetRow]
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans ?_
    exact (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans (jet_next_row _ _ _ _ _ _ _ _ hq hF hR)

#print axioms jet_pair_first
#print axioms jet_pair_second
#print axioms jet_pair_initial
#print axioms jet_pascal
#print axioms jet_pascal_first
#print axioms jet_pascal_last
#print axioms jet_row_body
#print axioms jet_row_succ
#print axioms jet_row_one
#print axioms jet_partial_row
#print axioms jet_next_row
#print axioms jet_binomial

end LeanProofs.IPRA.Algebra.FiniteSeries
