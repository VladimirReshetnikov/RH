import IPRADerivations.Algebra.DividedPowers.KummerLadderTop
import IPRADerivations.Algebra.DividedPowers.KummerLadderFacts
import IPRADerivations.Algebra.FiniteSeries.CutAbove

/-! # The top coefficients along the whole Kummer ladder

After step `k ≤ K` of the ladder for `p < 2^K`, with index `m = ⌊p / 2^(K−k)⌋`, the
pairs of `m` and `m + 1` satisfy `topFm` (`ladder_top`), provided
`(p + 1)² + 2 < N`. At `k = K` the first pair is that of `p`: for odd `p` its
numerator vanishes above `p²` with top coefficient `1`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `topFm` with the degree bounds as cut equations, for the induction. -/
def topCutFm (q F R S N P m : PTm n) : Fm PTm n :=
  (fstT P ≐ cutPast q F N (fstT P) (m * m)) ⋏ ((sndT P ≐ cutPast q F N (sndT P) (m * m)) ⋏
    ((entry (fstT P) (m * m) ≐ pick (rem m two) (coeffUnit q F R S) (coeffZero q F)) ⋏
      (entry (sndT P) (m * m) ≐ pick (rem m two) (coeffZero q F) (coeffUnit q F R S))))
omit [Coefficients] in
ipra_subst topCutFm [subst_cutPast,subst_entry,subst_pick,subst_coeffUnit,subst_coeffZero]

/-- The top invariant after step `k` of the ladder. -/
def ladderTopFm (q F R S N a p K k : PTm n) : Fm PTm n :=
  topCutFm q F R S N (fstT (kummerLadder q F R S N (jetConst q F N a) p K k)) (quo p (pw two (monus K k))) ⋏
    topCutFm q F R S N (sndT (kummerLadder q F R S N (jetConst q F N a) p K k)) (succ (quo p (pw two (monus K k))))
omit [Coefficients] in
ipra_subst ladderTopFm [subst_topCutFm,subst_kummerLadder,subst_jetConst,quo,pw]

theorem top_of_cut (q F R S N P m : PTm n) (h : Γ ⊢[PRAAx] topCutFm q F R S N P m) :
    Γ ⊢[PRAAx] topFm q F R S N P m := by
  unfold topCutFm at h
  unfold topFm
  exact .andI (vanish_of_cut _ _ _ _ h.andE₁) (.andI (vanish_of_cut _ _ _ _ h.andE₂.andE₁) h.andE₂.andE₂)

theorem cut_past_congr (q F N d : PTm n) {A A' : PTm n} (e : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] cutPast q F N A d ≐ cutPast q F N A' d := by
  ipra_rw [e] using [subst_cutPast]

theorem cut_of_seq (q F N d A x : PTm n) {f : PTm 2} (e : Γ ⊢[PRAAx] A ≐ sequence f N x)
    (h : Γ ⊢[PRAAx] jetVanishAbove q F N A d) : Γ ⊢[PRAAx] A ≐ cutPast q F N A d :=
  e.eqTrans ((cut_of_vanish q F N d x f (vanish_above_jet_congr q F N _ e.eqSymm h)).eqTrans
    (cut_past_congr q F N d e.eqSymm))

theorem top_cut_of_top (q F R S N P m x y : PTm n) {f g : PTm 2}
    (eB : Γ ⊢[PRAAx] fstT P ≐ sequence f N x) (eV : Γ ⊢[PRAAx] sndT P ≐ sequence g N y)
    (h : Γ ⊢[PRAAx] topFm q F R S N P m) : Γ ⊢[PRAAx] topCutFm q F R S N P m := by
  unfold topFm at h
  unfold topCutFm
  exact .andI (cut_of_seq q F N _ _ _ eB h.andE₁) (.andI (cut_of_seq q F N _ _ _ eV h.andE₂.andE₁) h.andE₂.andE₂)

theorem top_congr (q F R S N : PTm n) {P P' m m' : PTm n} (e : Γ ⊢[PRAAx] P ≐ P') (em : Γ ⊢[PRAAx] m ≐ m')
    (h : Γ ⊢[PRAAx] topFm q F R S N P' m') : Γ ⊢[PRAAx] topFm q F R S N P m := by
  ipra_rw [e,em] using [subst_topFm]
  exact h

omit [Coefficients] in
/-- A square below `(p + 1)²` is in range. -/
theorem square_range {x p N : PTm n} (hx : Γ ⊢[PRAAx] le x (succ p))
    (range : Γ ⊢[PRAAx] lt (succ (succ (succ p * succ p))) N) : Γ ⊢[PRAAx] lt (succ (succ (x * x))) N :=
  lt_of_le_of_lt (Order.succ_le_succ (Order.succ_le_succ (Common.mul_le_mul hx hx))) range

omit [Coefficients] in
theorem index_le (p K k : PTm n) : Γ ⊢[PRAAx] le (quo p (pw two (monus K k))) p :=
  Division.quo_le_self (Common.pos_of_one_le (pw_one_le Common.one_le_two _))

variable [ModularCoefficients]

theorem ladder_top_succ (q F R S N a p K k : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hk : Γ ⊢[PRAAx] lt k K)
    (range : Γ ⊢[PRAAx] lt (succ (succ (succ p * succ p))) N)
    (ih : Γ ⊢[PRAAx] ladderTopFm q F R S N a p K k) : Γ ⊢[PRAAx] ladderTopFm q F R S N a p K (succ k) := by
  let A := jetConst q F N a
  let X := kummerLadder q F R S N A p K k
  let m := quo p (pw two (monus K k))
  unfold ladderTopFm at ih ⊢
  have h0 := top_of_cut _ _ _ _ _ _ _ ih.andE₁
  have h1 := top_of_cut _ _ _ _ _ _ _ ih.andE₂
  have nxt := index_le (Γ := Γ) p K (succ k)
  have es := ladder_index_succ p K k hk
  have dc := rem_two_cases (Γ := Γ) (quo p (pw two (monus K (succ k))))
  -- the squares used by the steps
  have rmm : Γ ⊢[PRAAx] (m * m + m * m) + (m * m + m * m) ≐ (m + m) * (m + m) := by ipra_ring
  have rodd : Γ ⊢[PRAAx] succ (succ (succ ((m * m + m * m + m + m) + (m * m + m * m + m + m)))) ≐
      succ (succ (succ (m + m) * succ (m + m))) := by ipra_ring
  have rss : Γ ⊢[PRAAx] (succ m * succ m + succ m * succ m) + (succ m * succ m + succ m * succ m) ≐
      succ (succ (m + m)) * succ (succ (m + m)) := by ipra_ring
  ipra_cases dc as [d0,d1] with [h0,h1,nxt,es,range,rmm,rodd,rss,hq,hF,hR]
  · have eX : _ ⊢[PRAAx] kummerLadder q F R S N A p K (succ k) ≐
        pairT (doublePair q F R S N A (fstT X)) (oddPair q F R S N (fstT X) (sndT X)) :=
      (kummer_ladder_succ _ _ _ _ _ _ _ _ _).eqTrans (pick_zero _ _ d0)
    have em : _ ⊢[PRAAx] quo p (pw two (monus K (succ k))) ≐ m + m :=
      es.eqTrans ((congrAdd (.eqRefl _) d0).eqTrans (add_zero _))
    have le2 : _ ⊢[PRAAx] le (m + m) (succ p) := le_trans (le_congr em (.eqRefl _) nxt) (le_succ_self p)
    have le21 : _ ⊢[PRAAx] le (succ (m + m)) (succ p) := Order.succ_le_succ (le_congr em (.eqRefl _) nxt)
    have dr : _ ⊢[PRAAx] lt ((m * m + m * m) + (m * m + m * m)) N :=
      lt_congr rmm.eqSymm (.eqRefl _) (le_trans (le_trans (le_succ_self _) (le_succ_self _)) (square_range le2 range))
    have orr := lt_congr rodd.eqSymm (.eqRefl _) (square_range le21 range)
    have tD := top_double q F R S N a (fstT X) m hq hF hR h0 dr
    have tO := top_odd q F R S N (fstT X) (sndT X) m hq hF hR h0 h1 orr
    have e1 : _ ⊢[PRAAx] fstT (kummerLadder q F R S N A p K (succ k)) ≐ doublePair q F R S N A (fstT X) :=
      (congrFst eX).eqTrans (fst_pair _ _)
    have e2 : _ ⊢[PRAAx] sndT (kummerLadder q F R S N A p K (succ k)) ≐ oddPair q F R S N (fstT X) (sndT X) :=
      (congrSnd eX).eqTrans (snd_pair _ _)
    exact .andI (top_cut_of_top q F R S N _ _ _ _ ((congrFst e1).eqTrans (fst_pair _ _))
        ((congrSnd e1).eqTrans (snd_pair _ _)) (top_congr q F R S N e1 em tD))
      (top_cut_of_top q F R S N _ _ _ _ ((congrFst e2).eqTrans (fst_pair _ _))
        ((congrSnd e2).eqTrans (snd_pair _ _)) (top_congr q F R S N e2 (congrSucc em) tO))
  · have eX : _ ⊢[PRAAx] kummerLadder q F R S N A p K (succ k) ≐
        pairT (oddPair q F R S N (fstT X) (sndT X)) (doublePair q F R S N A (sndT X)) :=
      (kummer_ladder_succ _ _ _ _ _ _ _ _ _).eqTrans (pick_one _ _ d1)
    have em : _ ⊢[PRAAx] quo p (pw two (monus K (succ k))) ≐ succ (m + m) :=
      es.eqTrans ((congrAdd (.eqRefl _) d1).eqTrans ((add_succ _ _).eqTrans (congrSucc (add_zero _))))
    have le21 : _ ⊢[PRAAx] le (succ (m + m)) (succ p) :=
      le_trans (le_congr em (.eqRefl _) nxt) (le_succ_self p)
    have le22 : _ ⊢[PRAAx] le (succ (succ (m + m))) (succ p) := Order.succ_le_succ (le_congr em (.eqRefl _) nxt)
    have orr := lt_congr rodd.eqSymm (.eqRefl _) (square_range le21 range)
    have dr : _ ⊢[PRAAx] lt ((succ m * succ m + succ m * succ m) + (succ m * succ m + succ m * succ m)) N :=
      lt_congr rss.eqSymm (.eqRefl _) (le_trans (le_trans (le_succ_self _) (le_succ_self _)) (square_range le22 range))
    have tO := top_odd q F R S N (fstT X) (sndT X) m hq hF hR h0 h1 orr
    have tD := top_double q F R S N a (sndT X) (succ m) hq hF hR h1 dr
    have e1 : _ ⊢[PRAAx] fstT (kummerLadder q F R S N A p K (succ k)) ≐ oddPair q F R S N (fstT X) (sndT X) :=
      (congrFst eX).eqTrans (fst_pair _ _)
    have e2 : _ ⊢[PRAAx] sndT (kummerLadder q F R S N A p K (succ k)) ≐ doublePair q F R S N A (sndT X) :=
      (congrSnd eX).eqTrans (snd_pair _ _)
    exact .andI (top_cut_of_top q F R S N _ _ _ _ ((congrFst e1).eqTrans (fst_pair _ _))
        ((congrSnd e1).eqTrans (snd_pair _ _)) (top_congr q F R S N e1 em tO))
      (top_cut_of_top q F R S N _ _ _ _ ((congrFst e2).eqTrans (fst_pair _ _))
        ((congrSnd e2).eqTrans (snd_pair _ _))
        (top_congr q F R S N e2 ((congrSucc em).eqTrans (show _ ⊢[PRAAx] succ (succ (m + m)) ≐ succ m + succ m by
          ipra_ring)) tD))

omit [ModularCoefficients] in
theorem jet_zero_vanish_above (q F N d : PTm n) : Γ ⊢[PRAAx] jetVanishAbove q F N (jetZero q F N) d := by
  unfold jetVanishAbove
  ipra_enter [hi,_hd] using [subst_jetZero,subst_entry,subst_coeffZero]
  exact jet_zero_at _ _ _ _ hi

theorem ladder_top_zero (q F R S N a p K : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hpK : Γ ⊢[PRAAx] lt p (pw two K)) : Γ ⊢[PRAAx] ladderTopFm q F R S N a p K zero := by
  have hN1 : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two hN
  let X := kummerLadder q F R S N (jetConst q F N a) p K zero
  have e0 : Γ ⊢[PRAAx] X ≐ ladderStart q F R S N := kummer_ladder_zero _ _ _ _ _ _ _ _
  have m0 : Γ ⊢[PRAAx] quo p (pw two (monus K zero)) ≐ zero :=
    (congrAp2 quoF (.eqRefl p) (congrAp2 powF (monus_zero K) (.eqRefl two))).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le Common.one_le_two K)) hpK).andE₁
  have r0 : Γ ⊢[PRAAx] rem zero two ≐ zero := rem_zero two
  have r1 : Γ ⊢[PRAAx] rem (succ zero) two ≐ one :=
    (congrAp2 remF (congrSucc (add_zero zero)).eqSymm (.eqRefl two)).eqTrans (rem_double_succ zero)
  have z0 : Γ ⊢[PRAAx] zero * zero ≐ zero := mul_zero zero
  have o1 : Γ ⊢[PRAAx] succ zero * succ zero ≐ succ zero := by ipra_ring
  have unit1 : Γ ⊢[PRAAx] entry (jetUnit q F R S N) (succ zero) ≐ coeffZero q F :=
    (sequence_decode constantBody (i := succ zero) hN).eqTrans (constant_succ _ _ _ _)
  have first : Γ ⊢[PRAAx] topFm q F R S N (pairT (jetUnit q F R S N) (jetZero q F N)) zero := by
    unfold topFm
    refine .andI (vanish_above_jet_congr q F N _ (fst_pair _ _)
      (vanish_above_congr q F N _ z0.eqSymm (jet_const_vanish_above _ _ _ _)))
      (.andI (vanish_above_jet_congr q F N _ (snd_pair _ _) (jet_zero_vanish_above _ _ _ _))
        (.andI ?_ ?_))
    · exact (entry_congr (fst_pair _ _) z0).eqTrans ((jet_unit_at_zero _ _ _ _ _ hN1).eqTrans (pick_zero _ _ r0).eqSymm)
    · exact (entry_congr (snd_pair _ _) z0).eqTrans ((jet_zero_at _ _ _ _ hN1).eqTrans (pick_zero _ _ r0).eqSymm)
  have second : Γ ⊢[PRAAx] topFm q F R S N (pairT (jetUnit q F R S N) (indeterminateJet q F R S N)) (succ zero) := by
    unfold topFm
    refine .andI (vanish_above_jet_congr q F N _ (fst_pair _ _)
      (vanish_above_congr q F N _ o1.eqSymm (jet_vanish_above_mono q F N _ (jet_const_vanish_above _ _ _ _)
        (zero_le _))))
      (.andI (vanish_above_jet_congr q F N _ (snd_pair _ _)
        (vanish_above_congr q F N _ o1.eqSymm (jet_monomial_vanish_above _ _ _ _ _))) (.andI ?_ ?_))
    · exact (entry_congr (fst_pair _ _) o1).eqTrans (unit1.eqTrans (pick_one _ _ r1).eqSymm)
    · exact (entry_congr (snd_pair _ _) o1).eqTrans ((jet_monomial_hit _ _ _ _ _ _ hN (.eqRefl _)).eqTrans
        (pick_one _ _ r1).eqSymm)
  have f0 : Γ ⊢[PRAAx] fstT X ≐ pairT (jetUnit q F R S N) (jetZero q F N) := (congrFst e0).eqTrans (fst_pair _ _)
  have s0 : Γ ⊢[PRAAx] sndT X ≐ pairT (jetUnit q F R S N) (indeterminateJet q F R S N) :=
    (congrSnd e0).eqTrans (snd_pair _ _)
  unfold ladderTopFm
  exact .andI (top_cut_of_top q F R S N _ _ _ _ ((congrFst f0).eqTrans (fst_pair _ _))
      ((congrSnd f0).eqTrans (snd_pair _ _)) (top_congr q F R S N f0 m0 first))
    (top_cut_of_top q F R S N _ _ _ _ ((congrFst s0).eqTrans (fst_pair _ _))
      ((congrSnd s0).eqTrans (snd_pair _ _)) (top_congr q F R S N s0 (congrSucc m0) second))

/-- The top invariant after every step `k ≤ K`. -/
theorem ladder_top (q F R S N a p K k : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hN : Γ ⊢[PRAAx] le two N) (hpK : Γ ⊢[PRAAx] lt p (pw two K))
    (hkK : Γ ⊢[PRAAx] le k K) (range : Γ ⊢[PRAAx] lt (succ (succ (succ p * succ p))) N) :
    Γ ⊢[PRAAx] ladderTopFm q F R S N a p K k := by
  have base := ladder_top_zero q F R S N a p K hN hpK
  ipra_induct_upto k using [subst_ladderTopFm]
  · exact base
  · ipra_step [ih,less] with [base,hq,hF,hR,hN,hpK,hkK,range] using [subst_ladderTopFm]
    exact ladder_top_succ _ _ _ _ _ _ _ _ (var 0) hq hF hR (lt_of_lt_of_le less hkK) range ih

#print axioms ladder_top_succ
#print axioms ladder_top_zero
#print axioms ladder_top

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
