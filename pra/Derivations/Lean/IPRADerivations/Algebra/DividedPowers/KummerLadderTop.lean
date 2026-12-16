import IPRADerivations.Algebra.DividedPowers.KummerLadderTopFacts

/-! # Top coefficients along the Kummer ladder: the steps

`topFm P m`: both jets of the pair `P = (B, V)` vanish above `m²`, and their
entries at `m²` are `(1, 0)` for even `m` and `(0, 1)` for odd `m`.
`double_top_core` and `odd_top_core` compute the tops of the next pairs from the
tops of the current ones. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The tops of a pair at `m²`, by the parity of `m`. -/
def topFm (q F R S N P m : PTm n) : Fm PTm n :=
  jetVanishAbove q F N (fstT P) (m * m) ⋏ (jetVanishAbove q F N (sndT P) (m * m) ⋏
    ((entry (fstT P) (m * m) ≐ pick (rem m two) (coeffUnit q F R S) (coeffZero q F)) ⋏
      (entry (sndT P) (m * m) ≐ pick (rem m two) (coeffZero q F) (coeffUnit q F R S))))
omit [Coefficients] in
ipra_subst topFm [subst_jetVanishAbove,subst_entry,subst_pick,subst_coeffUnit,subst_coeffZero]

theorem mul_top (q F R S N : PTm n) {A B a b α β : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (hB : Γ ⊢[PRAAx] jetVanishAbove q F N B b)
    (ha : Γ ⊢[PRAAx] entry A a ≐ α) (hb : Γ ⊢[PRAAx] entry B b ≐ β) (hi : Γ ⊢[PRAAx] lt (a + b) N) :
    (Γ ⊢[PRAAx] jetVanishAbove q F N (jetMul q F R S N A B) (a + b)) ∧
      (Γ ⊢[PRAAx] entry (jetMul q F R S N A B) (a + b) ≐ coeffMul q F R S α β) :=
  ⟨jet_mul_vanish_above _ _ _ _ _ _ _ _ _ hq hA hB,
    (jet_mul_top _ _ _ _ _ _ _ _ _ hq hA hB hi).eqTrans (mul_pair_congr _ _ _ _ ha hb)⟩

theorem add_top (q F N : PTm n) {A B a α β : PTm n}
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (hB : Γ ⊢[PRAAx] jetVanishAbove q F N B a)
    (ha : Γ ⊢[PRAAx] entry A a ≐ α) (hb : Γ ⊢[PRAAx] entry B a ≐ β) (hi : Γ ⊢[PRAAx] lt a N) :
    (Γ ⊢[PRAAx] jetVanishAbove q F N (jetAdd q F N A B) a) ∧
      (Γ ⊢[PRAAx] entry (jetAdd q F N A B) a ≐ coeffAdd q F α β) :=
  ⟨jet_add_vanish_above _ _ _ _ _ _ hA hB, (jet_add_at _ _ _ _ _ _ hi).eqTrans (sum_congr _ _ ha hb)⟩

theorem scale_top (q F N c : PTm n) {A a α : PTm n}
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (ha : Γ ⊢[PRAAx] entry A a ≐ α) (hi : Γ ⊢[PRAAx] lt a N) :
    (Γ ⊢[PRAAx] jetVanishAbove q F N (jetScale q F N c A) a) ∧
      (Γ ⊢[PRAAx] entry (jetScale q F N c A) a ≐ coeffScale q F c α) :=
  ⟨jet_scale_vanish_above _ _ _ _ _ _ hA, (jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ ha)⟩

theorem vanish_above_congr (q F N A : PTm n) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] jetVanishAbove q F N A a) : Γ ⊢[PRAAx] jetVanishAbove q F N A b := by
  ipra_rw [e.eqSymm] using [subst_jetVanishAbove]
  exact h

theorem vanish_above_jet_congr (q F N a : PTm n) {A A' : PTm n} (e : Γ ⊢[PRAAx] A ≐ A')
    (h : Γ ⊢[PRAAx] jetVanishAbove q F N A' a) : Γ ⊢[PRAAx] jetVanishAbove q F N A a := by
  ipra_rw [e] using [subst_jetVanishAbove]
  exact h

theorem le_four_two (s : PTm n) : Γ ⊢[PRAAx] le (s + s) ((s + s) + (s + s)) := le_add_right _ _

/-- Tops of the doubled pair at `4s`, from the tops `(β, ν)` at `s`. -/
theorem double_top_core (q F R S N A P s β ν lam0 : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hAc : Γ ⊢[PRAAx] jetVanishAbove q F N A zero)
    (hB : Γ ⊢[PRAAx] jetVanishAbove q F N (fstT P) s) (hV : Γ ⊢[PRAAx] jetVanishAbove q F N (sndT P) s)
    (bt : Γ ⊢[PRAAx] entry (fstT P) s ≐ β) (vt : Γ ⊢[PRAAx] entry (sndT P) s ≐ ν)
    (bv : Γ ⊢[PRAAx] coeffMul q F R S ν β ≐ coeffZero q F)
    (lam : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S β β) (coeffScale q F (pred q) (coeffMul q F R S ν ν)) ≐ lam0)
    (lamsq : Γ ⊢[PRAAx] coeffMul q F R S lam0 lam0 ≐ coeffUnit q F R S)
    (range : Γ ⊢[PRAAx] lt ((s + s) + (s + s)) N) :
    (Γ ⊢[PRAAx] jetVanishAbove q F N (fstT (doublePair q F R S N A P)) ((s + s) + (s + s))) ∧
    (Γ ⊢[PRAAx] entry (fstT (doublePair q F R S N A P)) ((s + s) + (s + s)) ≐ coeffUnit q F R S) ∧
    (Γ ⊢[PRAAx] jetVanishAbove q F N (sndT (doublePair q F R S N A P)) ((s + s) + (s + s))) ∧
    (Γ ⊢[PRAAx] entry (sndT (doublePair q F R S N A P)) ((s + s) + (s + s)) ≐ coeffZero q F) := by
  have q1 := le_trans Common.one_le_two hq
  let B := fstT P
  let V := sndT P
  have r2 : Γ ⊢[PRAAx] lt (s + s) N := lt_of_le_of_lt (le_four_two s) range
  have BB := mul_top q F R S N q1 hB hB bt bt r2
  have VV := mul_top q F R S N q1 hV hV vt vt r2
  have VB := mul_top q F R S N q1 hV hB vt bt r2
  have sVV := scale_top q F N (pred q) VV.1 VV.2 r2
  have L := add_top q F N BB.1 sVV.1 BB.2 sVV.2 r2
  have Lsq := mul_top q F R S N q1 L.1 L.1 (L.2.eqTrans lam) (L.2.eqTrans lam) range
  -- the denominator
  have fB : Γ ⊢[PRAAx] fstT (doublePair q F R S N A P) ≐
      jetMul q F R S N (leadingJet q F R S N B V B V) (leadingJet q F R S N B V B V) := fst_pair _ _
  -- the numerator
  have VB0 := VB.2.eqTrans bv
  have s1 := add_top q F N VB.1 VB.1 VB0 VB0 r2
  have s2 := add_top q F N BB.1 VV.1 BB.2 VV.2 r2
  have Pp := mul_top q F R S N q1 s1.1 s2.1 (s1.2.eqTrans (empty_add_empty _ _)) s2.2 range
  have PP := add_top q F N Pp.1 Pp.1 (Pp.2.eqTrans (empty_left_product _ _ _ _ _))
    (Pp.2.eqTrans (empty_left_product _ _ _ _ _)) range
  have AA := mul_top q F R S N q1 hAc hAc (.eqRefl _) (.eqRefl _)
    (lt_congr (add_zero zero).eqSymm (.eqRefl _) (lt_of_le_of_lt (zero_le _) range))
  have VBVB := mul_top q F R S N q1 VB.1 VB.1 VB0 VB0 range
  have z4 : Γ ⊢[PRAAx] (zero + zero) + ((s + s) + (s + s)) ≐ (s + s) + (s + s) := by ipra_ring
  have last := mul_top q F R S N q1 AA.1 VBVB.1 (.eqRefl _) (VBVB.2.eqTrans (empty_product _ _ _ _ _))
    (lt_congr z4.eqSymm (.eqRefl _) range)
  have last1 := vanish_above_congr q F N _ z4 last.1
  have last2 := (entry_congr (.eqRefl _) z4.eqSymm).eqTrans (last.2.eqTrans (empty_product _ _ _ _ _))
  have tot := add_top q F N PP.1 last1 (PP.2.eqTrans (empty_add_empty _ _)) last2 range
  have fV : Γ ⊢[PRAAx] sndT (doublePair q F R S N A P) ≐ centerJet q F R S N A B V B V := snd_pair _ _
  refine ⟨vanish_above_jet_congr q F N _ fB Lsq.1, (entry_congr fB (.eqRefl _)).eqTrans (Lsq.2.eqTrans lamsq),
    vanish_above_jet_congr q F N _ fV tot.1, (entry_congr fV (.eqRefl _)).eqTrans (tot.2.eqTrans (empty_add_empty _ _))⟩

/-- Tops of the odd pair at `o = 2k + 1`, from the tops at `s` and `s'` with `s + s' = k + 1`. -/
theorem odd_top_core (q F R S N P P' s s' β ν β' ν' τ0 k : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hB : Γ ⊢[PRAAx] jetVanishAbove q F N (fstT P) s) (hV : Γ ⊢[PRAAx] jetVanishAbove q F N (sndT P) s)
    (hB' : Γ ⊢[PRAAx] jetVanishAbove q F N (fstT P') s') (hV' : Γ ⊢[PRAAx] jetVanishAbove q F N (sndT P') s')
    (bt : Γ ⊢[PRAAx] entry (fstT P) s ≐ β) (vt : Γ ⊢[PRAAx] entry (sndT P) s ≐ ν)
    (bt' : Γ ⊢[PRAAx] entry (fstT P') s' ≐ β') (vt' : Γ ⊢[PRAAx] entry (sndT P') s' ≐ ν')
    (lead0 : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S β β')
      (coeffScale q F (pred q) (coeffMul q F R S ν ν')) ≐ coeffZero q F)
    (trail : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S ν β')
      (coeffScale q F (pred q) (coeffMul q F R S ν' β)) ≐ τ0)
    (trsq : Γ ⊢[PRAAx] coeffMul q F R S τ0 τ0 ≐ coeffUnit q F R S)
    (hk : Γ ⊢[PRAAx] s + s' ≐ succ k)
    (range : Γ ⊢[PRAAx] lt (succ (succ (succ (k + k)))) N) :
    (Γ ⊢[PRAAx] jetVanishAbove q F N (fstT (oddPair q F R S N P P')) (succ (k + k))) ∧
    (Γ ⊢[PRAAx] entry (fstT (oddPair q F R S N P P')) (succ (k + k)) ≐ coeffZero q F) ∧
    (Γ ⊢[PRAAx] jetVanishAbove q F N (sndT (oddPair q F R S N P P')) (succ (k + k))) ∧
    (Γ ⊢[PRAAx] entry (sndT (oddPair q F R S N P P')) (succ (k + k)) ≐ coeffUnit q F R S) := by
  have q1 := le_trans Common.one_le_two hq
  let B := fstT P
  let V := sndT P
  let D := fstT P'
  let U := sndT P'
  let o := succ (k + k)
  have ro : Γ ⊢[PRAAx] lt o N := le_trans (le_succ_self _) (le_trans (le_succ_self _) range)
  have ro1 : Γ ⊢[PRAAx] lt (succ o) N := le_trans (le_succ_self _) range
  have twice : Γ ⊢[PRAAx] (s + s') + (s + s') ≐ succ (succ (k + k)) :=
    (congrAdd hk hk).eqTrans (by ipra_ring)
  have rss : Γ ⊢[PRAAx] lt (s + s') N :=
    lt_of_le_of_lt (le_add_right _ _) (lt_congr twice.eqSymm (.eqRefl _) ro1)
  have comm : Γ ⊢[PRAAx] s' + s ≐ s + s' := add_comm _ _
  -- leading jet
  have BD := mul_top q F R S N q1 hB hB' bt bt' rss
  have VU := mul_top q F R S N q1 hV hV' vt vt' rss
  have sVU := scale_top q F N (pred q) VU.1 VU.2 rss
  have L := add_top q F N BD.1 sVU.1 BD.2 sVU.2 rss
  have Lk : Γ ⊢[PRAAx] jetVanishAbove q F N (leadingJet q F R S N B V D U) k :=
    vanish_above_pred q F N _ k (vanish_above_congr q F N _ hk L.1)
      ((entry_congr (.eqRefl _) hk.eqSymm).eqTrans (L.2.eqTrans lead0))
  have rkk : Γ ⊢[PRAAx] lt (k + k) N := le_trans (le_succ_self _) ro
  have Lsq := mul_top q F R S N q1 Lk Lk (.eqRefl _) (.eqRefl _) rkk
  have fB : Γ ⊢[PRAAx] fstT (oddPair q F R S N P P') ≐
      jetMul q F R S N (leadingJet q F R S N B V D U) (leadingJet q F R S N B V D U) := fst_pair _ _
  -- trailing jet
  have VD := mul_top q F R S N q1 hV hB' vt bt' rss
  have UB := mul_top q F R S N q1 hV' hB vt' bt (lt_congr comm.eqSymm (.eqRefl _) rss)
  have UB1 := vanish_above_congr q F N _ comm UB.1
  have UB2 := (entry_congr (.eqRefl _) comm.eqSymm).eqTrans UB.2
  have sUB := scale_top q F N (pred q) UB1 UB2 rss
  have Tr := add_top q F N VD.1 sUB.1 VD.2 sUB.2 rss
  have Trsq := mul_top q F R S N q1 Tr.1 Tr.1 (Tr.2.eqTrans trail) (Tr.2.eqTrans trail)
    (lt_congr twice.eqSymm (.eqRefl _) ro1)
  have T1 := vanish_above_congr q F N _ twice Trsq.1
  have T2 := (entry_congr (.eqRefl _) twice.eqSymm).eqTrans (Trsq.2.eqTrans trsq)
  have fV : Γ ⊢[PRAAx] sndT (oddPair q F R S N P P') ≐
      lowerJet N (jetMul q F R S N (trailingJet q F R S N B V D U) (trailingJet q F R S N B V D U)) :=
    snd_pair _ _
  have W1 := lower_vanish_above q F N _ o _ T1 range
  have W2 := (lower_jet_at N _ o ro).eqTrans T2
  refine ⟨vanish_above_jet_congr q F N _ fB (jet_vanish_above_mono q F N _ Lsq.1 (le_succ_self _)),
    (entry_congr fB (.eqRefl _)).eqTrans (jet_vanish_above_at _ _ _ _ _ _ Lsq.1 ro (le_refl _)),
    vanish_above_jet_congr q F N _ fV W1, (entry_congr fV (.eqRefl _)).eqTrans W2⟩

section Parity

omit [Coefficients] in
theorem rem_double (m : PTm n) : Γ ⊢[PRAAx] rem (m + m) two ≐ zero :=
  (div_mod_unique_at (x := m + m) (d := two) (c := one) (q := m) (r := zero) (.eqRefl _) (by ipra_ring)
    (le_trans Common.one_le_two (le_refl two))).andE₂

omit [Coefficients] in
theorem rem_double_succ (m : PTm n) : Γ ⊢[PRAAx] rem (succ (m + m)) two ≐ one :=
  (div_mod_unique_at (x := succ (m + m)) (d := two) (c := one) (q := m) (r := one) (.eqRefl _) (by ipra_ring)
    (le_refl two)).andE₂

omit [Coefficients] in
theorem rem_succ_of_zero {m : PTm n} (h : Γ ⊢[PRAAx] rem m two ≐ zero) : Γ ⊢[PRAAx] rem (succ m) two ≐ one := by
  have dm := (div_mod_at (Γ := Γ) (x := m) (y := two) (c := one) (.eqRefl _)).andE₁
  refine (div_mod_unique_at (x := succ m) (d := two) (c := one) (q := quo m two) (r := one) (.eqRefl _) ?_
    (le_refl two)).andE₂
  exact (congrSucc (dm.eqTrans (congrAdd (.eqRefl _) h))).eqTrans (by ipra_ring)

omit [Coefficients] in
theorem rem_succ_of_one {m : PTm n} (h : Γ ⊢[PRAAx] rem m two ≐ one) : Γ ⊢[PRAAx] rem (succ m) two ≐ zero := by
  have dm := (div_mod_at (Γ := Γ) (x := m) (y := two) (c := one) (.eqRefl _)).andE₁
  refine (div_mod_unique_at (x := succ m) (d := two) (c := one) (q := succ (quo m two)) (r := zero) (.eqRefl _) ?_
    (le_trans Common.one_le_two (le_refl two))).andE₂
  exact (congrSucc (dm.eqTrans (congrAdd (.eqRefl _) h))).eqTrans (by ipra_ring)

end Parity

section Steps
variable [ModularCoefficients]

theorem top_double (q F R S N a P m : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (h : Γ ⊢[PRAAx] topFm q F R S N P m)
    (range : Γ ⊢[PRAAx] lt ((m * m + m * m) + (m * m + m * m)) N) :
    Γ ⊢[PRAAx] topFm q F R S N (doublePair q F R S N (jetConst q F N a) P) (m + m) := by
  have q1 := le_trans Common.one_le_two hq
  have hAc := jet_const_vanish_above (Γ := Γ) q F N a
  have idx : Γ ⊢[PRAAx] (m * m + m * m) + (m * m + m * m) ≐ (m + m) * (m + m) := by ipra_ring
  have ev := rem_double (Γ := Γ) m
  have tB := pick_zero (coeffUnit q F R S) (coeffZero q F) ev
  have tV := pick_zero (coeffZero q F) (coeffUnit q F R S) ev
  unfold topFm at h ⊢
  have hB := h.andE₁
  have hV := h.andE₂.andE₁
  have bt := h.andE₂.andE₂.andE₁
  have vt := h.andE₂.andE₂.andE₂
  have lamE : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S))
      (coeffScale q F (pred q) (coeffMul q F R S (coeffZero q F) (coeffZero q F))) ≐ coeffUnit q F R S :=
    (sum_congr _ _ (unit_square _ _ _ _ hq hF hR) ((scalar_right_congr _ _ _ (empty_left_product _ _ _ _ _)).eqTrans
      (scalar_zero_vec _ _ _))).eqTrans (add_unit_zero q F R S hq hF hR)
  have lamO : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffZero q F) (coeffZero q F))
      (coeffScale q F (pred q) (coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S))) ≐
        coeffScale q F (pred q) (coeffUnit q F R S) :=
    (sum_congr _ _ (empty_left_product _ _ _ _ _) (scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR))).eqTrans
      (zero_scalar _ _ _ _ q1)
  have nsq := neg_unit_square q F R S hq hF hR
  ipra_cases (rem_two_cases (Γ := Γ) m) as [z,o] with [hB,hV,bt,vt,hAc,range,idx,tB,tV,lamE,lamO,nsq,hq,hF,hR]
  · have core := double_top_core q F R S N (jetConst q F N a) P (m * m) _ _ _ hq hF hR hAc hB hV
      (bt.eqTrans (pick_zero _ _ z)) (vt.eqTrans (pick_zero _ _ z)) (empty_left_product _ _ _ _ _) lamE
      (unit_square _ _ _ _ hq hF hR) range
    exact .andI (vanish_above_congr q F N _ idx core.1) (.andI (vanish_above_congr q F N _ idx core.2.2.1)
      (.andI ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.1.eqTrans tB.eqSymm))
        ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.2.2.eqTrans tV.eqSymm))))
  · have core := double_top_core q F R S N (jetConst q F N a) P (m * m) _ _ _ hq hF hR hAc hB hV
      (bt.eqTrans (pick_one _ _ o)) (vt.eqTrans (pick_one _ _ o)) (empty_product _ _ _ _ _) lamO nsq range
    exact .andI (vanish_above_congr q F N _ idx core.1) (.andI (vanish_above_congr q F N _ idx core.2.2.1)
      (.andI ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.1.eqTrans tB.eqSymm))
        ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.2.2.eqTrans tV.eqSymm))))

theorem top_odd (q F R S N P P' m : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (h : Γ ⊢[PRAAx] topFm q F R S N P m)
    (h' : Γ ⊢[PRAAx] topFm q F R S N P' (succ m))
    (range : Γ ⊢[PRAAx] lt (succ (succ (succ ((m * m + m * m + m + m) + (m * m + m * m + m + m))))) N) :
    Γ ⊢[PRAAx] topFm q F R S N (oddPair q F R S N P P') (succ (m + m)) := by
  have q1 := le_trans Common.one_le_two hq
  let k := m * m + m * m + m + m
  have hk : Γ ⊢[PRAAx] m * m + succ m * succ m ≐ succ (m * m + m * m + m + m) := by ipra_ring
  have idx : Γ ⊢[PRAAx] succ ((m * m + m * m + m + m) + (m * m + m * m + m + m)) ≐
      succ (m + m) * succ (m + m) := by ipra_ring
  have od := rem_double_succ (Γ := Γ) m
  have tB := pick_one (coeffUnit q F R S) (coeffZero q F) od
  have tV := pick_one (coeffZero q F) (coeffUnit q F R S) od
  unfold topFm at h h' ⊢
  have hB := h.andE₁
  have hV := h.andE₂.andE₁
  have bt := h.andE₂.andE₂.andE₁
  have vt := h.andE₂.andE₂.andE₂
  have hB' := h'.andE₁
  have hV' := h'.andE₂.andE₁
  have bt' := h'.andE₂.andE₂.andE₁
  have vt' := h'.andE₂.andE₂.andE₂
  -- `m` even: tops `(1, 0)` and `(0, 1)`
  have leadE : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffUnit q F R S) (coeffZero q F))
      (coeffScale q F (pred q) (coeffMul q F R S (coeffZero q F) (coeffUnit q F R S))) ≐ coeffZero q F :=
    (sum_congr _ _ (empty_product _ _ _ _ _) ((scalar_right_congr _ _ _ (empty_left_product _ _ _ _ _)).eqTrans
      (scalar_zero_vec _ _ _))).eqTrans (empty_add_empty _ _)
  have trailE : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffZero q F) (coeffZero q F))
      (coeffScale q F (pred q) (coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S))) ≐
        coeffScale q F (pred q) (coeffUnit q F R S) :=
    (sum_congr _ _ (empty_left_product _ _ _ _ _) (scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR))).eqTrans
      (zero_scalar _ _ _ _ q1)
  -- `m` odd: tops `(0, 1)` and `(1, 0)`
  have leadO : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffZero q F) (coeffUnit q F R S))
      (coeffScale q F (pred q) (coeffMul q F R S (coeffUnit q F R S) (coeffZero q F))) ≐ coeffZero q F :=
    (sum_congr _ _ (empty_left_product _ _ _ _ _) ((scalar_right_congr _ _ _ (empty_product _ _ _ _ _)).eqTrans
      (scalar_zero_vec _ _ _))).eqTrans (empty_add_empty _ _)
  have trailO : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffUnit q F R S) (coeffUnit q F R S))
      (coeffScale q F (pred q) (coeffMul q F R S (coeffZero q F) (coeffZero q F))) ≐ coeffUnit q F R S :=
    (sum_congr _ _ (unit_square _ _ _ _ hq hF hR) ((scalar_right_congr _ _ _ (empty_left_product _ _ _ _ _)).eqTrans
      (scalar_zero_vec _ _ _))).eqTrans (add_unit_zero q F R S hq hF hR)
  have nsq := neg_unit_square q F R S hq hF hR
  have usq := unit_square q F R S hq hF hR
  ipra_cases (rem_two_cases (Γ := Γ) m) as [z,o] with [hB,hV,bt,vt,hB',hV',bt',vt',range,hk,idx,tB,tV,
    leadE,trailE,leadO,trailO,nsq,usq,hq,hF,hR]
  · have z' := rem_succ_of_zero z
    have core := odd_top_core q F R S N P P' (m * m) (succ m * succ m) _ _ _ _ _ k hq hF hR hB hV hB' hV'
      (bt.eqTrans (pick_zero _ _ z)) (vt.eqTrans (pick_zero _ _ z)) (bt'.eqTrans (pick_one _ _ z'))
      (vt'.eqTrans (pick_one _ _ z')) leadE trailE nsq hk range
    exact .andI (vanish_above_congr q F N _ idx core.1) (.andI (vanish_above_congr q F N _ idx core.2.2.1)
      (.andI ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.1.eqTrans tB.eqSymm))
        ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.2.2.eqTrans tV.eqSymm))))
  · have o' := rem_succ_of_one o
    have core := odd_top_core q F R S N P P' (m * m) (succ m * succ m) _ _ _ _ _ k hq hF hR hB hV hB' hV'
      (bt.eqTrans (pick_one _ _ o)) (vt.eqTrans (pick_one _ _ o)) (bt'.eqTrans (pick_zero _ _ o'))
      (vt'.eqTrans (pick_zero _ _ o')) leadO trailO usq hk range
    exact .andI (vanish_above_congr q F N _ idx core.1) (.andI (vanish_above_congr q F N _ idx core.2.2.1)
      (.andI ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.1.eqTrans tB.eqSymm))
        ((entry_congr (.eqRefl _) idx.eqSymm).eqTrans (core.2.2.2.eqTrans tV.eqSymm))))

end Steps

#print axioms mul_top
#print axioms add_top
#print axioms double_top_core
#print axioms odd_top_core
#print axioms top_double
#print axioms top_odd

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
