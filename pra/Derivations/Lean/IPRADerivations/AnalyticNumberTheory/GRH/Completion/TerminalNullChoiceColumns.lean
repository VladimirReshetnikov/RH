import IPRADerivations.Foundations.NaturalHistogram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceGain

/-! # The column multiplicities of one lift

Write m for the initial rank, h for the rank increment and g for
the half-gap. Below the next rank m+(j+1)h, the source has A long
columns of height one, the shifted weight at m, and 2g−h columns
at each of m+h through m+jh in steps of h. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.NaturalHistogram
  (hits count subst_count delta_at weighted_count)
open LeanProofs.IPRA.Foundations.NaturalGram (dot terms_at)
open LeanProofs.IPRA.Foundations.NaturalMinimum (removed subst_removed)
open LeanProofs.IPRA.Foundations.FamilyComposition (map_family_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def level (m h i : PTm n) := m+succ i*h
def levels : PTm 2 := level (fstT (var 1)) (sndT (var 1)) (var 0)
def levelSum (m h j : PTm n) := ap2 (sumF levels) j (pairT m h)
def baseShift (m h : PTm n) := quo (m+h) two
def initial (W m h g : PTm n) := monus (W+succ two*g) (baseShift m h)
def extra (h g : PTm n) := monus (two*g) h
def baseOffset (m h g : PTm n) := monus (succ two*g) (baseShift m h)
def columnOffset (m h j g : PTm n) := baseOffset m h g + j*extra h g
def boxOffset (m h j g : PTm n) := m*baseOffset m h g + extra h g*levelSum m h j

ipra_subst level
ipra_subst levelSum
ipra_subst baseShift [quo,subst_ap2]
ipra_subst initial
ipra_subst extra
ipra_subst baseOffset
ipra_subst columnOffset
ipra_subst boxOffset

theorem levels_at (m h i : PTm n) :
    Γ ⊢[PRAAx] inst2 levels i (pairT m h) ≐ level m h i := by
  ipra_eval [levels,subst_level]

theorem level_strict (m h i j : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx] lt (level m h i) (level m h j) := by
  unfold level
  ipra_le 𝔞 h * sl hi + sl hh

theorem initial_split (W m h g : PTm n) (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g)) :
    Γ ⊢[PRAAx] initial W m h g ≐ W+baseOffset m h g := by
  have e : Γ ⊢[PRAAx] W+succ two*g ≐ baseShift m h + (W+baseOffset m h g) := by
    unfold baseOffset
    ipra_lc natEq (eq_add_of_le room)
  exact (congrMonus e (.eqRefl _)).eqTrans (add_monus' _ _)

def columnBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  eqb one (var 0)*fstT a + eqb (fstT c) (var 0)*sndT a +
    fstT b * count levels (sndT b) c (var 0)

def columns (A W m h j g : PTm n) :=
  sequence columnBody (level m h j)
    (pairT (pairT A (initial W m h g)) (pairT (pairT (extra h g) j) (pairT m h)))
ipra_subst columns [subst_sequence]

theorem columns_at (A W m h j g u : PTm n) (hu : Γ ⊢[PRAAx] lt u (level m h j)) :
    Γ ⊢[PRAAx] entry (columns A W m h j g) u ≐
      eqb one u*A + eqb m u*initial W m h g + extra h g*count levels j (pairT m h) u := by
  refine (sequence_decode columnBody hu).eqTrans ?_
  ipra_eval [columnBody,subst_count,subst_eqb]

/- Price all three statistics in one pass. Z is the price of a
height-one column after marking, U the price of another column and
V the price of each of its boxes. -/
private def price : PTm 2 :=
  let a := sndT (var 1)
  eqb (var 0) one*fstT (var 1) + low (var 0)*(fstT a + sndT a*var 0)

private theorem price_at (Z U V i : PTm n) :
    Γ ⊢[PRAAx] inst2 price i (pairT Z (pairT U V)) ≐ eqb i one*Z + low i*(U+V*i) := by
  ipra_eval [price,subst_low,subst_eqb]

private theorem price_one (Z U V : PTm n) :
    Γ ⊢[PRAAx] inst2 price one (pairT Z (pairT U V)) ≐ Z := by
  ipra_rw [price_at]
  unfold low
  ipra_rw! [eqb_of_eq (.eqRefl one),monus_self]

private theorem price_above (Z U V i : PTm n) (hi : Γ ⊢[PRAAx] lt one i) :
    Γ ⊢[PRAAx] inst2 price i (pairT Z (pairT U V)) ≐ U+V*i := by
  ipra_rw [price_at]
  unfold low
  ipra_rw! [eqb_of_ne (Order.ne_symm (Common.ne_of_lt hi)),monus_zero]

private theorem high_price (Z U V m h j : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] dot price (oB (hits levels)) (level m h j)
      (pairT Z (pairT U V)) (pairT j (pairT m h)) ≐ U*j+V*levelSum m h j := by
  refine (weighted_count _ _ _ _ _ _ ?_).eqTrans ?_
  · ipra_enter [hi] with [hh] using [subst_level]
    exact lt_congr (levels_at _ _ _).eqSymm (.eqRefl _) (level_strict _ _ _ _ hh hi)
  · unfold levelSum
    ipra_sum_lin on j [_hi] with [hm]
    ipra_scope i sh Δ shifting [m,h]
    have above := lt_of_lt_of_le hm (le_add_right m' (succ i*h'))
    ipra_rw! [map_family_at,levels_at,price_above _ _ _ _ above] using [subst_inst2]

private theorem price_total (A W m h j g M X U V : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h) :
    let K := columns A W m h j g
    let N := level m h j
    Γ ⊢[PRAAx] X*singletons M K N + U*lowColumns K N + V*lowBoxes K N ≐
      A*(X*eqb M zero) + initial W m h g*(U+V*m) + extra h g*(U*j+V*levelSum m h j) := by
  intro K N
  have top : Γ ⊢[PRAAx] lt m N := by
    unfold N level
    ipra_le 𝔞 j * 𝔞 h + sl hh
  let Z := X*eqb M zero
  let Y := pairT Z (pairT U V)
  have a := (sum_delta price (x := Y) (lt_of_lt_of_le hm (le_of_lt top))).eqTrans (price_one Z U V)
  have b := (sum_delta price (x := Y) top).eqTrans (price_above Z U V m hm)
  have c := high_price Z U V m h j hm hh
  refine Prf.eqTrans ?_ (congrAdd (congrAdd (congrMul (.eqRefl _) a)
    (congrMul (.eqRefl _) b)) (congrMul (.eqRefl _) c))
  unfold singletons lowColumns lowBoxes dot
  ipra_sum_lin on N [hi] using [N,K,Y,Z,subst_level,subst_columns,subst_extra,subst_initial,subst_eqb]
  rw [low_at,box_at]
  ipra_rw [singleton_at,columns_at _ _ _ _ _ _ _ hi,delta_at,delta_at,terms_at,price_at]
  unfold singleton count
  ipra_ring

/-- The offsets depend on the stage and are identical at the two endpoints. -/
theorem column_reads (A W m h j g M : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g)) :
    let K := columns A W m h j g
    let N := level m h j
    Γ ⊢[PRAAx] singletons M K N ≐ A*eqb M zero ⋏
      lowColumns K N ≐ W+columnOffset m h j g ⋏ lowBoxes K N ≐ m*W+boxOffset m h j g := by
  intro K N
  have a := price_total A W m h j g M one zero zero hm hh
  have b := price_total A W m h j g M zero one zero hm hh
  have c := price_total A W m h j g M zero zero one hm hh
  have e := initial_split W m h g room
  unfold columnOffset boxOffset
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_lc natEq a
  · ipra_lc natEq b + natEq e
  · ipra_lc natEq c + 𝔞 m*natEq e

def tableBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  columns (entry (fstT a) (var 0)) (entry (sndT a) (var 0)) (fstT b) (sndT b) (fstT c) (sndT c)

/-- The complete table for all Q sites, indexed first by site and then by height. -/
def table (A W m h j g Q : PTm n) :=
  sequence tableBody Q (pairT (pairT A W) (pairT (pairT m h) (pairT j g)))
ipra_subst table [subst_sequence]

theorem table_at (A W m h j g Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (table A W m h j g Q) s ≐ columns (entry A s) (entry W s) m h j g := by
  refine (sequence_decode tableBody hs).eqTrans ?_
  ipra_eval [tableBody,subst_entry,subst_columns]

/-- The gain on two actual rows, for any surviving marks. -/
theorem table_gain (q M A W m h j g Q s t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hs : Γ ⊢[PRAAx] lt s Q) (ht : Γ ⊢[PRAAx] lt t Q) :
    let K := table A W m h j g Q
    let L := entry A s * eqb (entry M s) zero
    let R := entry A t * eqb (entry M t) zero
    let B := columnOffset m h j g
    let H := boxOffset m h j g
    Γ ⊢[PRAAx] deduction q (entry M s) (entry M t) (entry K s) (entry K t) (level m h j)
        + excess q (entry A s) (entry W s) (entry W t) m + removed (entry A s) L (q*entry W t) ≐
      entry A s + (m*entry W s+H) + (entry W s+B) +
        correction q L R (entry W s) (entry W t) m B H := by
  intro K L R B H
  have a := column_reads (entry A s) (entry W s) m h j g (entry M s) hm hh room
  have b := column_reads (entry A t) (entry W t) m h j g (entry M t) hm hh room
  have kept := le_congr a.andE₁.eqSymm (Common.mul_one_right (entry A s))
    (mul_le_mul_left (entry A s) (Common.eqb_le_one (entry M s) zero))
  have e := deduction_gain_balance q (entry M s) (entry M t) _ _ _ _ _ _ _ _ _
    hq kept b.andE₂.andE₁ a.andE₂.andE₂ b.andE₂.andE₂
  ipra_rw [a.andE₁,b.andE₁,a.andE₂.andE₂,a.andE₂.andE₁] at e using [subst_removed,subst_correction]
  unfold K
  ipra_rw [table_at _ _ _ _ _ _ _ _ hs,table_at _ _ _ _ _ _ _ _ ht] using [subst_deduction]
  exact e

#print axioms table_at
#print axioms table_gain
#print axioms levels_at
#print axioms level_strict
#print axioms initial_split
#print axioms columns_at
#print axioms column_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage
