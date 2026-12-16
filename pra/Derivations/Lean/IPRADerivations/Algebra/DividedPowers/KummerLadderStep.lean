import IPRADerivations.Algebra.DividedPowers.KummerLadderInvariant

/-! # The evaluation invariant along the whole Kummer ladder

After step `k ≤ K` of the ladder for `p < 2^K`, with index `m = ⌊p / 2^(K−k)⌋`,
the two pairs carry `T^(2k) · (ev V − x · ev B) = 0` for the first coordinates
of `[m]P` and `[m+1]P` (`ladder_eval`). The step splits inside the theory on the
digit and on `m = 0` or `m = s + 1` (`KummerFacts`), and uses
`eval_double_step`, `eval_odd_step`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A table context over one more hypothesis. -/
def weakenContext (c : TableContext Γ) (φ : Fm PTm n) : TableContext (φ :: Γ) where
  q := c.q
  F := c.F
  R := c.R
  S := c.S
  N := c.N
  hq := c.hq.wk
  hF := c.hF.wk
  hR := c.hR.wk

/-- The invariant after step `k` of the ladder for `p`, at length `d + 1`. -/
def ladderEvalFm (q F R S d a p K k : PTm n) : Fm PTm n :=
  pairEvalFm q F R S d a (jetPower q F R S (succ d) (indeterminateJet q F R S (succ d)) (k + k))
      (xOf q F R S d a (quo p (pw two (monus K k))))
      (fstT (kummerLadder q F R S (succ d) (jetConst q F (succ d) a) p K k)) ⋏
    pairEvalFm q F R S d a (jetPower q F R S (succ d) (indeterminateJet q F R S (succ d)) (k + k))
      (xOf q F R S d a (succ (quo p (pw two (monus K k)))))
      (sndT (kummerLadder q F R S (succ d) (jetConst q F (succ d) a) p K k))
omit [Coefficients] in
ipra_subst ladderEvalFm [subst_pairEvalFm,subst_jetPower,subst_indeterminateJet,subst_xOf,subst_kummerLadder,
  subst_jetConst,quo,pw]

variable [ModularCoefficients]

theorem ladder_pow_succ (c : TableContext Γ) (k : PTm n) :
    let b := atLength c (succ c.N)
    let T := indeterminateJet c.q c.F c.R c.S (succ c.N)
    ofJet b (jetPower c.q c.F c.R c.S (succ c.N) T (succ k + succ k)) =
      ofJet b (jetPower c.q c.F c.R c.S (succ c.N) T (k + k)) * (ofJet b T * ofJet b T) := by
  intro b T
  have e : Γ ⊢[PRAAx] jetPower c.q c.F c.R c.S (succ c.N) T (succ k + succ k) ≐
      jetPower c.q c.F c.R c.S (succ c.N) T (succ (succ (k + k))) := by
    ipra_rw [show Γ ⊢[PRAAx] succ k + succ k ≐ succ (succ (k + k)) by ipra_ring] using [subst_jetPower]
  rw [of_jet_congr b (e.eqTrans ((jet_power_succ _ _ _ _ _ _ _).eqTrans
    (jet_mul_congr' (jet_power_succ _ _ _ _ _ _ _)))), of_jet_mul, of_jet_mul]
  ring
where
  jet_mul_congr' {X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) :
      Γ ⊢[PRAAx] jetMul c.q c.F c.R c.S (succ c.N) X (indeterminateJet c.q c.F c.R c.S (succ c.N)) ≐
        jetMul c.q c.F c.R c.S (succ c.N) Y (indeterminateJet c.q c.F c.R c.S (succ c.N)) := by
    ipra_rw [h] using [subst_jetMul]

theorem step_digit_zero (c : TableContext Γ) (a p K k : PTm n) (hN2 : Γ ⊢[PRAAx] le two c.N)
    (hk : Γ ⊢[PRAAx] lt k K) (hd : Γ ⊢[PRAAx] ladderDigit p K k ≐ zero)
    (KF : KummerFacts c a (quo p (pw two (monus K k))))
    (ih : Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K k) :
    Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K (succ k) := by
  let b := atLength c (succ c.N)
  have hN1 : Γ ⊢[PRAAx] le one c.N := le_trans Common.one_le_two hN2
  have pos := table_modulus_pos c
  have low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) one :=
    vanish_one_of_initial c.q c.F (succ c.N) (cubic_iteration_initial _ _ _ _ _ _ _ pos)
  let A := jetConst c.q c.F (succ c.N) a
  let X := kummerLadder c.q c.F c.R c.S (succ c.N) A p K k
  let m := quo p (pw two (monus K k))
  let Tt := indeterminateJet c.q c.F c.R c.S (succ c.N)
  unfold ladderEvalFm at ih
  have inv0 := (pair_eval_iff c a _ _ _ low).mp ih.andE₁
  have inv1 := (pair_eval_iff c a _ _ _ low).mp ih.andE₂
  have lc := ladder_initial c.q c.F c.R c.S (succ c.N) A p K k c.hq c.hF c.hR (Order.succ_le_succ hN1)
  unfold stateInitialFm at lc
  have hV := lc.andE₂.andE₁
  have hV' := lc.andE₂.andE₂.andE₂
  obtain ⟨w, hX, hw⟩ := formal_x_square c a (Common.lt_succ_of_le hN2)
  unfold KummerFacts at KF
  dsimp only at KF
  obtain ⟨kd, ka, kd'⟩ := KF
  have et := ladder_pow_succ c k
  dsimp only at et
  have dbl := eval_double_step c a (fstT X) low inv0 kd
  have odd := eval_odd_step c a (fstT X) (sndT X) low hN1 hV hV' inv0 inv1 ka hX hw
  have eX : Γ ⊢[PRAAx] kummerLadder c.q c.F c.R c.S (succ c.N) A p K (succ k) ≐
      pairT (doublePair c.q c.F c.R c.S (succ c.N) A (fstT X)) (oddPair c.q c.F c.R c.S (succ c.N) (fstT X) (sndT X)) :=
    (kummer_ladder_succ _ _ _ _ _ _ _ _ _).eqTrans (pick_zero _ _ hd)
  have em : Γ ⊢[PRAAx] quo p (pw two (monus K (succ k))) ≐ m + m :=
    (ladder_index_succ p K k hk).eqTrans ((congrAdd (.eqRefl _) hd).eqTrans (add_zero _))
  unfold ladderEvalFm
  refine .andI ((pair_eval_iff c a _ _ _ low).mpr ?_) ((pair_eval_iff c a _ _ _ low).mpr ?_)
  · rw [et, of_jet_congr b (xof_congr _ _ _ _ _ _ em),
      of_jet_congr b ((congrSnd (congrFst eX)).eqTrans (congrSnd (fst_pair _ _))),
      of_jet_congr b ((congrFst (congrFst eX)).eqTrans (congrFst (fst_pair _ _)))]
    linear_combination (ofJet b Tt * ofJet b Tt) * dbl
  · rw [et, of_jet_congr b (xof_congr _ _ _ _ _ _ (congrSucc em)),
      of_jet_congr b ((congrSnd (congrSnd eX)).eqTrans (congrSnd (snd_pair _ _))),
      of_jet_congr b ((congrFst (congrSnd eX)).eqTrans (congrFst (snd_pair _ _)))]
    linear_combination odd

theorem step_digit_one (c : TableContext Γ) (a p K k : PTm n) (hN2 : Γ ⊢[PRAAx] le two c.N)
    (hk : Γ ⊢[PRAAx] lt k K) (hd : Γ ⊢[PRAAx] ladderDigit p K k ≐ one)
    (KF : KummerFacts c a (quo p (pw two (monus K k))))
    (ih : Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K k) :
    Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K (succ k) := by
  let b := atLength c (succ c.N)
  have hN1 : Γ ⊢[PRAAx] le one c.N := le_trans Common.one_le_two hN2
  have pos := table_modulus_pos c
  have low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) one :=
    vanish_one_of_initial c.q c.F (succ c.N) (cubic_iteration_initial _ _ _ _ _ _ _ pos)
  let A := jetConst c.q c.F (succ c.N) a
  let X := kummerLadder c.q c.F c.R c.S (succ c.N) A p K k
  let m := quo p (pw two (monus K k))
  let Tt := indeterminateJet c.q c.F c.R c.S (succ c.N)
  unfold ladderEvalFm at ih
  have inv0 := (pair_eval_iff c a _ _ _ low).mp ih.andE₁
  have inv1 := (pair_eval_iff c a _ _ _ low).mp ih.andE₂
  have lc := ladder_initial c.q c.F c.R c.S (succ c.N) A p K k c.hq c.hF c.hR (Order.succ_le_succ hN1)
  unfold stateInitialFm at lc
  have hV := lc.andE₂.andE₁
  have hV' := lc.andE₂.andE₂.andE₂
  obtain ⟨w, hX, hw⟩ := formal_x_square c a (Common.lt_succ_of_le hN2)
  unfold KummerFacts at KF
  dsimp only at KF
  obtain ⟨kd, ka, kd'⟩ := KF
  have et := ladder_pow_succ c k
  dsimp only at et
  have dbl := eval_double_step c a (sndT X) low inv1 kd'
  have odd := eval_odd_step c a (fstT X) (sndT X) low hN1 hV hV' inv0 inv1 ka hX hw
  have eX : Γ ⊢[PRAAx] kummerLadder c.q c.F c.R c.S (succ c.N) A p K (succ k) ≐
      pairT (oddPair c.q c.F c.R c.S (succ c.N) (fstT X) (sndT X)) (doublePair c.q c.F c.R c.S (succ c.N) A (sndT X)) :=
    (kummer_ladder_succ _ _ _ _ _ _ _ _ _).eqTrans (pick_one _ _ hd)
  have em : Γ ⊢[PRAAx] quo p (pw two (monus K (succ k))) ≐ succ (m + m) :=
    (ladder_index_succ p K k hk).eqTrans ((congrAdd (.eqRefl _) hd).eqTrans
      ((add_succ _ _).eqTrans (congrSucc (add_zero _))))
  unfold ladderEvalFm
  refine .andI ((pair_eval_iff c a _ _ _ low).mpr ?_) ((pair_eval_iff c a _ _ _ low).mpr ?_)
  · rw [et, of_jet_congr b (xof_congr _ _ _ _ _ _ em),
      of_jet_congr b ((congrSnd (congrFst eX)).eqTrans (congrSnd (fst_pair _ _))),
      of_jet_congr b ((congrFst (congrFst eX)).eqTrans (congrFst (fst_pair _ _)))]
    linear_combination odd
  · rw [et, of_jet_congr b (xof_congr _ _ _ _ _ _ (congrSucc em)),
      of_jet_congr b ((congrSnd (congrSnd eX)).eqTrans (congrSnd (snd_pair _ _))),
      of_jet_congr b ((congrFst (congrSnd eX)).eqTrans (congrFst (snd_pair _ _)))]
    linear_combination (ofJet b Tt * ofJet b Tt) * dbl

/-- One step of the invariant, splitting on the digit and on the index. -/
theorem ladder_eval_succ (c : TableContext Γ) (a h p K k : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN2 : Γ ⊢[PRAAx] le two c.N) (hk : Γ ⊢[PRAAx] lt k K)
    (ih : Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K k) :
    Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K (succ k) := by
  have dc := rem_two_cases (Γ := Γ) (quo p (pw two (monus K (succ k))))
  have mc := zero_or_succ (Γ := Γ) (quo p (pw two (monus K k)))
  ipra_cases dc as [d0,d1] with [ih,hk,hq,hN2,mc]
  · ipra_cases mc as [z,s] with [ih,hk,hq,hN2,d0]
    · exact step_digit_zero (weakenContext (weakenContext c _) _) a p K k hN2 hk d0
        (kummer_facts_zero _ a h _ hq (le_trans Common.one_le_two hN2) z) ih
    · exact step_digit_zero (weakenContext (weakenContext c _) _) a p K k hN2 hk d0
        (kummer_facts_succ _ a h _ _ hq (le_trans Common.one_le_two hN2) s) ih
  · ipra_cases mc as [z,s] with [ih,hk,hq,hN2,d1]
    · exact step_digit_one (weakenContext (weakenContext c _) _) a p K k hN2 hk d1
        (kummer_facts_zero _ a h _ hq (le_trans Common.one_le_two hN2) z) ih
    · exact step_digit_one (weakenContext (weakenContext c _) _) a p K k hN2 hk d1
        (kummer_facts_succ _ a h _ _ hq (le_trans Common.one_le_two hN2) s) ih

/-- The invariant at the start, for `p < 2^K`: index `0`, pairs `(1, 0)` and `(1, Y)`. -/
theorem ladder_eval_zero (c : TableContext Γ) (a p K : PTm n) (hN2 : Γ ⊢[PRAAx] le two c.N)
    (hpK : Γ ⊢[PRAAx] lt p (pw two K)) :
    Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K zero := by
  let b := atLength c (succ c.N)
  have hN1 : Γ ⊢[PRAAx] le one c.N := le_trans Common.one_le_two hN2
  have pos := table_modulus_pos c
  have low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) one :=
    vanish_one_of_initial c.q c.F (succ c.N) (cubic_iteration_initial _ _ _ _ _ _ _ pos)
  let A := jetConst c.q c.F (succ c.N) a
  let Tt := indeterminateJet c.q c.F c.R c.S (succ c.N)
  let X := kummerLadder c.q c.F c.R c.S (succ c.N) A p K zero
  have e0 : Γ ⊢[PRAAx] X ≐ ladderStart c.q c.F c.R c.S (succ c.N) := kummer_ladder_zero _ _ _ _ _ _ _ _
  have m0 : Γ ⊢[PRAAx] quo p (pw two (monus K zero)) ≐ zero :=
    (congrAp2 quoF (.eqRefl p) (congrAp2 powF (monus_zero K) (.eqRefl two))).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le Common.one_le_two K)) hpK).andE₁
  have t0 : ofJet b (jetPower c.q c.F c.R c.S (succ c.N) Tt (zero + zero)) = 1 :=
    (of_jet_congr b ((show Γ ⊢[PRAAx] jetPower c.q c.F c.R c.S (succ c.N) Tt (zero + zero) ≐
      jetPower c.q c.F c.R c.S (succ c.N) Tt zero by ipra_rw [add_zero zero] using [subst_jetPower]).eqTrans
      (jet_power_zero _ _ _ _ _ _))).trans (of_jet_one b)
  have x0 : ofJet b (xOf c.q c.F c.R c.S c.N a (quo p (pw two (monus K zero)))) = 0 :=
    (of_jet_congr b ((xof_congr _ _ _ _ _ _ m0).eqTrans (xof_zero _ _ _ _ _ _))).trans (of_jet_zero b)
  have x1 : ofJet b (xOf c.q c.F c.R c.S c.N a (succ (quo p (pw two (monus K zero))))) =
      ofJet b (cubicIteration c.q c.F c.R c.S c.N a c.N) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ (congrSucc m0)).eqTrans ((xof_succ _ _ _ _ _ _ _).eqTrans
      ((congrFst (point_iteration_zero _ _ _ _ _ _ _ _)).eqTrans (fst_pair _ _))))
  have v0 : ofJet b (sndT (fstT X)) = 0 :=
    (of_jet_congr b ((congrSnd (congrFst e0)).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))).trans
      (of_jet_zero b)
  have v1 : ofJet b (sndT (sndT X)) = ofJet b Tt :=
    of_jet_congr b ((congrSnd (congrSnd e0)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  have b1 : ofJet b (fstT (sndT X)) = 1 :=
    (of_jet_congr b ((congrFst (congrSnd e0)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))).trans
      (of_jet_one b)
  have hY := evaluation_indeterminate c _ low hN1
  unfold ladderEvalFm
  refine .andI ((pair_eval_iff c a _ _ _ low).mpr ?_) ((pair_eval_iff c a _ _ _ low).mpr ?_)
  · rw [t0, x0, v0, map_zero]; ring
  · rw [t0, x1, v1, b1, map_one, hY]; ring

/-- The invariant after every step `k ≤ K`, for an odd modulus and `p < 2^K`. -/
theorem ladder_eval (c : TableContext Γ) (a h p K k : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN2 : Γ ⊢[PRAAx] le two c.N) (hpK : Γ ⊢[PRAAx] lt p (pw two K)) (hkK : Γ ⊢[PRAAx] le k K) :
    Γ ⊢[PRAAx] ladderEvalFm c.q c.F c.R c.S c.N a p K k := by
  have base := ladder_eval_zero c a p K hN2 hpK
  ipra_induct_upto k using [subst_ladderEvalFm]
  · exact base
  · ipra_step [ih,less] with [base,hq,hN2,hpK,hkK] using [subst_ladderEvalFm]
    exact ladder_eval_succ (weakenContext (stepContext c _) _) (Syn.shift a) (Syn.shift h) (Syn.shift p) (Syn.shift K) (var 0)
      hq hN2 (lt_of_lt_of_le less hkK) ih

#print axioms ladder_pow_succ
#print axioms step_digit_zero
#print axioms step_digit_one
#print axioms ladder_eval_succ
#print axioms ladder_eval_zero
#print axioms ladder_eval

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
