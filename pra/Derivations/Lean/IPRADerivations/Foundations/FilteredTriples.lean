import IPRADerivations.Foundations.TripleIndex
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Core.EvalTactics

/-! # Enumerating a decidable subset of a family of square arrays

The predicate reads a flat address and the pair of stride and payload.
The three coordinate programs take just a rank and a shared parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Foundations.FilteredTriples

open_ipra
open TripleIndex
open FilteredEnumeration (rank sel sel_spec sel_rank rank_lt_size)
open FilteredEnumerationCode (subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} (K : PTm 2)

def data (M B p : PTm n) := pairT M (pairT B p)
def count (M B p : PTm n) := rank K (M*B*B) (pairT B p)
def code (w M B p : PTm n) := sel K w (M*B*B) (pairT B p)

ipra_subst data
ipra_subst count [rank]
ipra_subst code

def address : PTm 2 :=
  code K (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def out : PTm 2 := first (fstT (sndT (var 1))) (address K)
def row : PTm 2 := second (fstT (sndT (var 1))) (address K)
def col : PTm 2 := third (fstT (sndT (var 1))) (address K)

section
variable (w M B p : PTm n)

theorem address_at : Γ ⊢[PRAAx] inst2 (address K) w (data M B p) ≐ code K w M B p := by
  ipra_eval [address,data,subst_code]

theorem out_at :
    Γ ⊢[PRAAx] inst2 (out K) w (data M B p) ≐ first B (code K w M B p) := by
  have h := address_at (Γ := Γ) K w M B p
  simp only [out,inst2,subst_first,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  unfold inst2 at h
  ipra_rw [h]
  unfold data
  ipra_rw [snd_pair _ _,fst_pair _ _]

theorem row_at :
    Γ ⊢[PRAAx] inst2 (row K) w (data M B p) ≐ second B (code K w M B p) := by
  have h := address_at (Γ := Γ) K w M B p
  simp only [row,inst2,subst_second,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  unfold inst2 at h
  ipra_rw [h]
  unfold data
  ipra_rw [snd_pair _ _,fst_pair _ _]

theorem col_at :
    Γ ⊢[PRAAx] inst2 (col K) w (data M B p) ≐ third B (code K w M B p) := by
  have h := address_at (Γ := Γ) K w M B p
  simp only [col,inst2,subst_third,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  unfold inst2 at h
  ipra_rw [h]
  unfold data
  ipra_rw [snd_pair _ _,fst_pair _ _]

end

variable {K : PTm 2} {w M B p i k m : PTm n}

theorem spec (hw : Γ ⊢[PRAAx] lt w (count K M B p)) :
    Γ ⊢[PRAAx] lt (code K w M B p) (M*B*B) ⋏
      neg (inst2 K (code K w M B p) (pairT B p) ≐ zero) ⋏
      rank K (code K w M B p) (pairT B p) ≐ w :=
  sel_spec K hw

theorem coordinates (hw : Γ ⊢[PRAAx] lt w (count K M B p)) :
    let d := data M B p
    Γ ⊢[PRAAx] lt (inst2 (out K) w d) M ⋏ lt (inst2 (row K) w d) B ⋏ lt (inst2 (col K) w d) B := by
  intro d
  unfold d
  ipra_rw [out_at,row_at,col_at]
  exact bounds (spec hw).andE₁

private theorem decode {t : PTm n} (h : Γ ⊢[PRAAx] t ≐ pack B i k m)
    (hk : Γ ⊢[PRAAx] lt k B) (hm : Γ ⊢[PRAAx] lt m B) :
    Γ ⊢[PRAAx] first B t ≐ i ⋏ second B t ≐ k ⋏ third B t ≐ m := by
  ipra_rw [h]
  exact .andI (first_pack i hk hm) (.andI (second_pack i hk hm) (third_pack i hk hm))

theorem locate (hi : Γ ⊢[PRAAx] lt i M) (hk : Γ ⊢[PRAAx] lt k B)
    (hm : Γ ⊢[PRAAx] lt m B) (h : Γ ⊢[PRAAx] neg (inst2 K (pack B i k m) (pairT B p) ≐ zero)) :
    let d := data M B p
    let r := rank K (pack B i k m) (pairT B p)
    Γ ⊢[PRAAx] lt r (count K M B p) ⋏ inst2 (out K) r d ≐ i ⋏
      inst2 (row K) r d ≐ k ⋏ inst2 (col K) r d ≐ m := by
  intro d r
  have ht := pack_lt hi hk hm
  have eq : Γ ⊢[PRAAx] code K r M B p ≐ pack B i k m := sel_rank K ht h
  refine .andI (rank_lt_size K ht h) ?_
  have e := decode eq hk hm
  exact .andI ((out_at K r M B p).eqTrans e.andE₁)
    (.andI ((row_at K r M B p).eqTrans e.andE₂.andE₁) ((col_at K r M B p).eqTrans e.andE₂.andE₂))

theorem recover (hw : Γ ⊢[PRAAx] lt w (count K M B p)) :
    let d := data M B p
    let t := pack B (inst2 (out K) w d) (inst2 (row K) w d) (inst2 (col K) w d)
    Γ ⊢[PRAAx] neg (inst2 K t (pairT B p) ≐ zero) ⋏ rank K t (pairT B p) ≐ w := by
  intro d t
  have e : Γ ⊢[PRAAx] t ≐ code K w M B p := by
    unfold t d
    ipra_rw [out_at,row_at,col_at]
    exact unpack (spec hw).andE₁
  have a := (spec hw).andE₂
  refine .andI (.impI (a.andE₁.wk.impE ?_)) ?_
  · exact (congrInst2 K e.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0
  exact (congrAp2 (sumF (BoundedReflection.sgB K)) e (.eqRefl _)).eqTrans a.andE₂

#print axioms coordinates
#print axioms locate
#print axioms recover

end LeanProofs.IPRA.Foundations.FilteredTriples
