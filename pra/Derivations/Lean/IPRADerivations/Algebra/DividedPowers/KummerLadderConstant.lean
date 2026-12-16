import IPRADerivations.Algebra.DividedPowers.KummerLadder
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.Order
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Constant terms along the Kummer ladder

Every pair `(B, V)` of the ladder has `B₀ = 1` and `V₀ = 0` (`ladder_initial`).
So the trailing jet of two pairs has no constant term, its square vanishes below
row two, and `trailing² = Y · lowerJet (trailing²)` exactly. At the end `B₀ = 1`
gives `Ψ(0) = 1` for the denominator of the degree-`p²` model. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

section Entries

theorem add_unit_zero (q F R S : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffZero q F) ≐ coeffUnit q F R S :=
  (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) (unit_square _ _ _ _ hq hF hR).eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans (unit_square _ _ _ _ hq hF hR)))

theorem mul_at_zero' (q F R S N : PTm n) {A B a b : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hN : Γ ⊢[PRAAx] le two N) (hA : Γ ⊢[PRAAx] entry A zero ≐ a) (hB : Γ ⊢[PRAAx] entry B zero ≐ b) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) zero ≐ coeffMul q F R S a b :=
  (jet_mul_at_zero _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hN)).eqTrans
    (mul_pair_congr _ _ _ _ hA hB)

theorem mul_zero_left' (q F R S N : PTm n) {A B : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hN : Γ ⊢[PRAAx] le two N) (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) zero ≐ coeffZero q F :=
  (mul_at_zero' q F R S N hq hN hA (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem add_zero_zero' (q F N : PTm n) {A B : PTm n} (hN : Γ ⊢[PRAAx] le two N)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (jetAdd q F N A B) zero ≐ coeffZero q F :=
  (jet_add_at _ _ _ _ _ _ (le_trans Common.one_le_two hN)).eqTrans
    ((sum_congr _ _ hA hB).eqTrans (empty_add_empty _ _))

theorem scale_zero' (q F N c : PTm n) {A : PTm n} (hN : Γ ⊢[PRAAx] le two N)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (jetScale q F N c A) zero ≐ coeffZero q F :=
  (jet_scale_at _ _ _ _ _ _ (le_trans Common.one_le_two hN)).eqTrans
    ((scalar_right_congr _ _ _ hA).eqTrans (scalar_zero_vec _ _ _))

theorem leading_at_zero (q F R S N : PTm n) {B V D U : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hN : Γ ⊢[PRAAx] le two N)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q F R S)
    (hV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero q F) (hD : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (leadingJet q F R S N B V D U) zero ≐ coeffUnit q F R S :=
  (jet_add_at _ _ _ _ _ _ (le_trans Common.one_le_two hN)).eqTrans
    ((sum_congr _ _ ((mul_at_zero' q F R S N hq hN hB hD).eqTrans (unit_square _ _ _ _ hq hF hR))
      (scale_zero' q F N _ hN (mul_zero_left' q F R S N hq hN hV))).eqTrans (add_unit_zero q F R S hq hF hR))

theorem trailing_at_zero (q F R S N : PTm n) {B V D U : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hN : Γ ⊢[PRAAx] le two N) (hV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero q F)
    (hU : Γ ⊢[PRAAx] entry U zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (trailingJet q F R S N B V D U) zero ≐ coeffZero q F :=
  add_zero_zero' q F N hN (mul_zero_left' q F R S N hq hN hV) (scale_zero' q F N _ hN (mul_zero_left' q F R S N hq hN hU))

theorem center_at_zero (q F R S N : PTm n) {A B V : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hN : Γ ⊢[PRAAx] le two N) (hV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (centerJet q F R S N A B V B V) zero ≐ coeffZero q F := by
  have vb : Γ ⊢[PRAAx] entry (jetMul q F R S N V B) zero ≐ coeffZero q F := mul_zero_left' q F R S N hq hN hV
  have s1 := add_zero_zero' q F N hN vb vb
  have P := mul_zero_left' q F R S N (B := jetAdd q F N (jetMul q F R S N B B) (jetMul q F R S N V V)) hq hN s1
  have last : Γ ⊢[PRAAx] entry (jetMul q F R S N (jetMul q F R S N A A)
      (jetMul q F R S N (jetMul q F R S N V B) (jetMul q F R S N V B))) zero ≐ coeffZero q F :=
    (mul_at_zero' q F R S N hq hN (.eqRefl _) (mul_zero_left' q F R S N hq hN vb)).eqTrans (empty_product _ _ _ _ _)
  exact add_zero_zero' q F N hN (add_zero_zero' q F N hN P P) last

omit [Coefficients] in
theorem vanish_one_of_initial [Coefficients] (q F N : PTm n) {A : PTm n}
    (h0 : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) : Γ ⊢[PRAAx] jetVanish q F N A one := by
  unfold jetVanish
  ipra_enter [_hi,h1] with [h0] using [subst_entry,subst_coeffZero]
  have i0 : _ ⊢[PRAAx] var 0 ≐ zero := le_antisymm (Common.le_of_lt_succ h1) (zero_le _)
  exact (entry_congr (.eqRefl _) i0).eqTrans h0

theorem lower_square_at_zero (q F R S N : PTm n) {Z : PTm n} (hN : Γ ⊢[PRAAx] le two N)
    (h0 : Γ ⊢[PRAAx] entry Z zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (lowerJet N (jetMul q F R S N Z Z)) zero ≐ coeffZero q F := by
  have v := jet_vanish_mul q F R S N Z Z one one (vanish_one_of_initial q F N h0) (vanish_one_of_initial q F N h0)
  have two' : Γ ⊢[PRAAx] lt one (one + one) := le_congr (.eqRefl _) (by ipra_ring) (le_refl two)
  exact (lower_jet_at _ _ _ (le_trans Common.one_le_two hN)).eqTrans (jet_vanish_at _ _ _ _ _ _ v hN two')

end Entries

/-- Both pairs of a ladder state have `B₀ = 1` and `V₀ = 0`. -/
def stateInitialFm (q F R S X : PTm n) : Fm PTm n :=
  (entry (fstT (fstT X)) zero ≐ coeffUnit q F R S) ⋏ ((entry (sndT (fstT X)) zero ≐ coeffZero q F) ⋏
    ((entry (fstT (sndT X)) zero ≐ coeffUnit q F R S) ⋏ (entry (sndT (sndT X)) zero ≐ coeffZero q F)))
omit [Coefficients] in
ipra_subst stateInitialFm [subst_entry,subst_coeffUnit,subst_coeffZero]

theorem double_initial (q F R S N A P : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hN : Γ ⊢[PRAAx] le two N)
    (hB : Γ ⊢[PRAAx] entry (fstT P) zero ≐ coeffUnit q F R S) (hV : Γ ⊢[PRAAx] entry (sndT P) zero ≐ coeffZero q F) :
    (Γ ⊢[PRAAx] entry (fstT (doublePair q F R S N A P)) zero ≐ coeffUnit q F R S) ∧
      (Γ ⊢[PRAAx] entry (sndT (doublePair q F R S N A P)) zero ≐ coeffZero q F) := by
  have L := leading_at_zero q F R S N (U := sndT P) hq hF hR hN hB hV hB
  refine ⟨(entry_congr (fst_pair _ _) (.eqRefl _)).eqTrans ((mul_at_zero' q F R S N hq hN L L).eqTrans
    (unit_square _ _ _ _ hq hF hR)), ?_⟩
  exact (entry_congr (snd_pair _ _) (.eqRefl _)).eqTrans (center_at_zero q F R S N hq hN hV)

theorem odd_initial (q F R S N P P' : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hN : Γ ⊢[PRAAx] le two N)
    (hB : Γ ⊢[PRAAx] entry (fstT P) zero ≐ coeffUnit q F R S) (hV : Γ ⊢[PRAAx] entry (sndT P) zero ≐ coeffZero q F)
    (hB' : Γ ⊢[PRAAx] entry (fstT P') zero ≐ coeffUnit q F R S)
    (hV' : Γ ⊢[PRAAx] entry (sndT P') zero ≐ coeffZero q F) :
    (Γ ⊢[PRAAx] entry (fstT (oddPair q F R S N P P')) zero ≐ coeffUnit q F R S) ∧
      (Γ ⊢[PRAAx] entry (sndT (oddPair q F R S N P P')) zero ≐ coeffZero q F) := by
  have L := leading_at_zero q F R S N (U := sndT P') hq hF hR hN hB hV hB'
  refine ⟨(entry_congr (fst_pair _ _) (.eqRefl _)).eqTrans ((mul_at_zero' q F R S N hq hN L L).eqTrans
    (unit_square _ _ _ _ hq hF hR)), ?_⟩
  exact (entry_congr (snd_pair _ _) (.eqRefl _)).eqTrans
    (lower_square_at_zero q F R S N hN (trailing_at_zero q F R S N hq hN hV hV'))

theorem state_initial_of_pairs (q F R S : PTm n) {P P' : PTm n}
    (hB : Γ ⊢[PRAAx] entry (fstT P) zero ≐ coeffUnit q F R S) (hV : Γ ⊢[PRAAx] entry (sndT P) zero ≐ coeffZero q F)
    (hB' : Γ ⊢[PRAAx] entry (fstT P') zero ≐ coeffUnit q F R S)
    (hV' : Γ ⊢[PRAAx] entry (sndT P') zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] stateInitialFm q F R S (pairT P P') := by
  unfold stateInitialFm
  exact .andI ((entry_congr (congrFst (fst_pair _ _)) (.eqRefl _)).eqTrans hB)
    (.andI ((entry_congr (congrSnd (fst_pair _ _)) (.eqRefl _)).eqTrans hV)
      (.andI ((entry_congr (congrFst (snd_pair _ _)) (.eqRefl _)).eqTrans hB')
        ((entry_congr (congrSnd (snd_pair _ _)) (.eqRefl _)).eqTrans hV')))

theorem state_initial_congr (q F R S : PTm n) {X X' : PTm n} (e : Γ ⊢[PRAAx] X ≐ X')
    (h : Γ ⊢[PRAAx] stateInitialFm q F R S X') : Γ ⊢[PRAAx] stateInitialFm q F R S X := by
  unfold stateInitialFm at h ⊢
  exact .andI ((entry_congr (congrFst (congrFst e)) (.eqRefl _)).eqTrans h.andE₁)
    (.andI ((entry_congr (congrSnd (congrFst e)) (.eqRefl _)).eqTrans h.andE₂.andE₁)
      (.andI ((entry_congr (congrFst (congrSnd e)) (.eqRefl _)).eqTrans h.andE₂.andE₂.andE₁)
        ((entry_congr (congrSnd (congrSnd e)) (.eqRefl _)).eqTrans h.andE₂.andE₂.andE₂)))

theorem step_initial (q F R S N A bit X : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hN : Γ ⊢[PRAAx] le two N)
    (hbit : Γ ⊢[PRAAx] (bit ≐ zero) ⋎ (bit ≐ one)) (h : Γ ⊢[PRAAx] stateInitialFm q F R S X) :
    Γ ⊢[PRAAx] stateInitialFm q F R S (ladderStep q F R S N A bit X) := by
  unfold stateInitialFm at h
  have hB := h.andE₁
  have hV := h.andE₂.andE₁
  have hB' := h.andE₂.andE₂.andE₁
  have hV' := h.andE₂.andE₂.andE₂
  have d := double_initial q F R S N A (fstT X) hq hF hR hN hB hV
  have d' := double_initial q F R S N A (sndT X) hq hF hR hN hB' hV'
  have o := odd_initial q F R S N (fstT X) (sndT X) hq hF hR hN hB hV hB' hV'
  have zero_case := state_initial_of_pairs q F R S d.1 d.2 o.1 o.2
  have one_case := state_initial_of_pairs q F R S o.1 o.2 d'.1 d'.2
  unfold ladderStep
  ipra_cases hbit as [z,w] with [zero_case,one_case]
  · exact state_initial_congr q F R S (pick_zero _ _ z) zero_case
  · exact state_initial_congr q F R S (pick_one _ _ w) one_case

theorem ladder_initial (q F R S N A p K k : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] stateInitialFm q F R S (kummerLadder q F R S N A p K k) := by
  have hN1 : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two hN
  have base : Γ ⊢[PRAAx] stateInitialFm q F R S (ladderStart q F R S N) :=
    state_initial_of_pairs q F R S
      ((entry_congr (fst_pair _ _) (.eqRefl _)).eqTrans (jet_unit_at_zero _ _ _ _ _ hN1))
      ((entry_congr (snd_pair _ _) (.eqRefl _)).eqTrans (jet_zero_at _ _ _ _ hN1))
      ((entry_congr (fst_pair _ _) (.eqRefl _)).eqTrans (jet_unit_at_zero _ _ _ _ _ hN1))
      ((entry_congr (snd_pair _ _) (.eqRefl _)).eqTrans
        (jet_monomial_miss _ _ _ _ _ _ hN1 (.impI (succ_ne_zero (a := zero) Prf.hyp0))))
  ipra_induct k using [subst_stateInitialFm,subst_kummerLadder]
  · exact state_initial_congr q F R S (kummer_ladder_zero _ _ _ _ _ _ _ _) base
  · ipra_step [ih] with [hq,hF,hR,hN] using [subst_stateInitialFm,subst_kummerLadder]
    exact state_initial_congr _ _ _ _ (kummer_ladder_succ _ _ _ _ _ _ _ _ _)
      (step_initial _ _ _ _ _ _ _ _ hq hF hR hN (rem_two_cases _) ih)

#print axioms leading_at_zero
#print axioms trailing_at_zero
#print axioms center_at_zero
#print axioms lower_square_at_zero
#print axioms ladder_initial

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
