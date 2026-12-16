import IPRADerivations.Algebra.FiniteSeries.LowestRow
import IPRADerivations.Algebra.FiniteSeries.EvaluationInjective
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveFrobenius

/-! # Multiplication by a prime vanishes below the square of the prime

Work over coefficients modulo a prime `q`. Let `f` be a normalized
series without constant term whose rows prime to `q` vanish (for the
multiplication series of `q`, the vanishing of its Euler derivative).
Suppose `f` commutes, row by row, with a series `G` of linear row
`g·1` for the primitive residue `g`, and with a series `H` whose
linear row `α` is invertible and satisfies `α^q = −α`. Then `f`
vanishes below `q²`.

By induction over the rows `m < q²`. A row prime to `q` vanishes by
hypothesis. For `m = jq` the lowest-row identity
(`commuting_lowest_row`) gives `g^m·f_m = g·f_m` against `G` and
`−α·f_m = α·f_m` against `H`. For `2 ≤ j < q`, `g^(jq) ≢ g`
(`primitive_frobenius_ne`); for `j = 1`, `−1 ≢ 1`. Either way the scalar
cancels (`scale_cancel_prime`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primitiveSeed subst_primitiveSeed primitive_frobenius_ne rem_eq_of_dvd_opposite)
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rows of `f` at indices prime to `q` vanish. -/
def rowsAway (q F N f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (dvd (Syn.shift q) (var 0)) ⟶
    entry (Syn.shift f) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst rowsAway [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_coeffZero]

/-- `g∘f` and `f∘g` agree in every row `m ≤ d`. -/
def commuteRows (q F R S d f g : PTm n) :=
  Fm.all (le (var 0) (Syn.shift d) ⟶
    entry (evalJet (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift d)
      (succ (Syn.shift d)) (Syn.shift g) (Syn.shift f)) (var 0) ≐
    entry (evalJet (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift d)
      (succ (Syn.shift d)) (Syn.shift f) (Syn.shift g)) (var 0))
omit [Coefficients] in
ipra_subst commuteRows [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_evalJet]

theorem rows_away_at (q F N f i : PTm n) (h : Γ ⊢[PRAAx] rowsAway q F N f)
    (hi : Γ ⊢[PRAAx] lt i N) (hnd : Γ ⊢[PRAAx] neg (dvd q i)) :
    Γ ⊢[PRAAx] entry f i ≐ coeffZero q F := by
  ipra_elim h at i with [hi,hnd] using [rowsAway,subst_entry,subst_coeffZero]

theorem commute_rows_at (q F R S d f g m : PTm n) (h : Γ ⊢[PRAAx] commuteRows q F R S d f g)
    (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d (succ d) g f) m ≐ entry (evalJet q F R S d (succ d) f g) m := by
  ipra_elim h at m with [hm] using [commuteRows,subst_entry,subst_evalJet]

theorem scalar_left_congr (q F A : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A := by
  ipra_rw [h] using [subst_coeffScale]

variable [ModularCoefficients]

/-- If `a·X = b·X` for a normalized `X` and `q ∤ a + (q−1)·b` for the prime `q`, then `X = 0`. -/
theorem scale_cancel_prime (q F a b X : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X) (ne : Γ ⊢[PRAAx] neg (dvd q (a + pred q * b)))
    (h : Γ ⊢[PRAAx] coeffScale q F a X ≐ coeffScale q F b X) :
    Γ ⊢[PRAAx] X ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq.andE₁
  have hM := Common.pos_of_one_le pos
  let e := a + pred q * b
  have qb : Γ ⊢[PRAAx] b + pred q * b ≐ q * b :=
    (add_comm _ _).eqTrans ((succ_mul _ _).eqSymm.eqTrans (congrMul hM.eqSymm (.eqRefl b)))
  have dqb : Γ ⊢[PRAAx] dvd q (b + pred q * b) :=
    (congrAp2 remF qb (.eqRefl _)).eqTrans
      (div_mod_unique_at (x := q * b) (q := b) (r := zero) hM (add_zero _).eqSymm pos).andE₂
  have ze : Γ ⊢[PRAAx] coeffScale q F e X ≐ coeffZero q F :=
    (scalar_add_vec q F a (pred q * b) X pos).eqTrans
      ((sum_congr _ _ h (.eqRefl _)).eqTrans
        ((scalar_add_vec q F b (pred q * b) X pos).eqSymm.eqTrans
          (ModularCoefficients.coeff_scale_dvd q F _ X pos dqb)))
  have fermat := RSA.fermat_unit_at hq ne
  have predq : Γ ⊢[PRAAx] pred q ≐ succ (monus q two) :=
    (congrPred (prime_eq_succ_succ hq)).eqTrans (pred_succ _)
  have split : Γ ⊢[PRAAx] pw e (pred q) ≐ pw e (monus q two) * e :=
    (congrAp2 powF predq (.eqRefl e)).eqTrans (pw_succ e (monus q two))
  refine hX.eqSymm.eqTrans ?_
  refine (coeff_scale_rem q F one X pos).eqTrans ?_
  refine (scalar_left_congr q F X fermat.eqSymm).eqTrans ?_
  refine (coeff_scale_rem q F _ X pos).eqSymm.eqTrans ?_
  refine (scalar_left_congr q F X split).eqTrans ?_
  refine (scale_mul q F _ e X pos).eqSymm.eqTrans ?_
  exact (scalar_right_congr q F _ ze).eqTrans (scalar_zero_vec _ _ _)

/-- A normalized coefficient fixed by the unit. -/
theorem scale_one_of_fixed (q F R S X : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) X ≐ X) :
    Γ ⊢[PRAAx] coeffScale q F one X ≐ X :=
  (scalar_right_congr q F one fix.eqSymm).eqTrans ((one_product _ _ _ _ _ _ hq).eqTrans fix)

/-- Row `m = jq` with `2 ≤ j < q` vanishes by commutation with the primitive residue. -/
theorem primitive_row_zero (q F R S d f G m j : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fixm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry f m) ≐ entry f m)
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) f m) (hG : Γ ⊢[PRAAx] jetVanish q F (succ d) G one)
    (G1 : Γ ⊢[PRAAx] entry G one ≐ coeffScalar q F R S (primitiveSeed q))
    (comm : Γ ⊢[PRAAx] commuteRows q F R S d f G)
    (hm1 : Γ ⊢[PRAAx] le one m) (hmd : Γ ⊢[PRAAx] le m d)
    (hmj : Γ ⊢[PRAAx] m ≐ j * q) (hj : Γ ⊢[PRAAx] le two j) (hjq : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] entry f m ≐ coeffZero q F := by
  have h2 := hq.andE₁
  have pos := le_trans Common.one_le_two h2
  let g := primitiveSeed q
  let u := coeffUnit q F R S
  let X := entry f m
  have low := commuting_lowest_row q F R S d f G m h2 hF hR hd hv hG hm1 hmd
    (commute_rows_at q F R S d f G m comm hmd)
  have fixr : Γ ⊢[PRAAx] coeffMul q F R S X u ≐ X := (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans fixm
  have lhs : Γ ⊢[PRAAx] coeffMul q F R S X (coeffPower q F R S (entry G one) m) ≐
      coeffScale q F (pw g m) X :=
    (mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_power_congr _ _ _ _ G1 (.eqRefl _)).eqTrans
      (coeff_scalar_power _ _ _ _ _ _ h2 hF hR))).eqTrans
      ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (scalar_right_congr _ _ _ fixr))
  have rhs : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S (entry G one) u) X ≐ coeffScale q F g X :=
    (mul_pair_congr _ _ _ _ ((mul_pair_congr _ _ _ _ G1 (.eqRefl _)).eqTrans
      ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
        (scalar_right_congr _ _ _ (unit_square _ _ _ _ h2 hF hR)))) (.eqRefl _)).eqTrans
      ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ fixm))
  have ne : Γ ⊢[PRAAx] neg (dvd q (pw g m + pred q * g)) := by
    refine .impI ?_
    have same := rem_eq_of_dvd_opposite q (pw g m) g pos.wk Prf.hyp0
    exact (primitive_frobenius_ne q j hq hj hjq).wk.impE
      ((congrAp2 remF (congrAp2 powF hmj.wk.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans same)
  exact scale_cancel_prime q F (pw g m) g X hq (scale_one_of_fixed _ _ _ _ _ pos fixm) ne
    (lhs.eqSymm.eqTrans (low.eqTrans rhs))

/-- Row `q` vanishes by commutation with a series whose linear row `α` is invertible and
satisfies `α^q = −α`. -/
theorem frobenius_row_zero (q F R S d f H α w m : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fixm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry f m) ≐ entry f m)
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) f m) (hH : Γ ⊢[PRAAx] jetVanish q F (succ d) H one)
    (H1 : Γ ⊢[PRAAx] entry H one ≐ α)
    (αfix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (αinv : Γ ⊢[PRAAx] coeffMul q F R S α w ≐ coeffUnit q F R S)
    (αfrob : Γ ⊢[PRAAx] coeffPower q F R S α q ≐ coeffScale q F (pred q) α)
    (htwo : Γ ⊢[PRAAx] neg (dvd q (pred q + pred q * one)))
    (comm : Γ ⊢[PRAAx] commuteRows q F R S d f H)
    (hm1 : Γ ⊢[PRAAx] le one m) (hmd : Γ ⊢[PRAAx] le m d) (hmq : Γ ⊢[PRAAx] m ≐ q) :
    Γ ⊢[PRAAx] entry f m ≐ coeffZero q F := by
  have h2 := hq.andE₁
  have pos := le_trans Common.one_le_two h2
  let u := coeffUnit q F R S
  let X := entry f m
  let Y := coeffMul q F R S X α
  have low := commuting_lowest_row q F R S d f H m h2 hF hR hd hv hH hm1 hmd
    (commute_rows_at q F R S d f H m comm hmd)
  have lhs : Γ ⊢[PRAAx] coeffMul q F R S X (coeffPower q F R S (entry H one) m) ≐
      coeffScale q F (pred q) Y :=
    (mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_power_congr _ _ _ _ H1 hmq).eqTrans αfrob)).eqTrans
      (coeff_scalar_right _ _ _ _ _ _ _ pos hF)
  have rhs : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S (entry H one) u) X ≐ coeffScale q F one Y :=
    (mul_pair_congr _ _ _ _ ((mul_pair_congr _ _ _ _ H1 (.eqRefl _)).eqTrans
      ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans αfix)) (.eqRefl _)).eqTrans
      ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (one_product _ _ _ _ _ _ pos).eqSymm)
  have Y0 := scale_cancel_prime q F (pred q) one Y hq (one_product _ _ _ _ _ _ pos) htwo
    (lhs.eqSymm.eqTrans (low.eqTrans rhs))
  have fixr : Γ ⊢[PRAAx] coeffMul q F R S X u ≐ X := (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans fixm
  exact fixr.eqSymm.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl _) αinv.eqSymm).eqTrans
    ((coeff_mul_assoc _ _ _ _ _ _ _ h2 hF hR).eqSymm.eqTrans
      ((mul_pair_congr _ _ _ _ Y0 (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))))


/-- One row below `q²`, given that `f` vanishes below it. -/
theorem prime_square_row (q F R S d f G H α w m : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) f ≐ f)
    (away : Γ ⊢[PRAAx] rowsAway q F (succ d) f)
    (hG : Γ ⊢[PRAAx] jetVanish q F (succ d) G one)
    (G1 : Γ ⊢[PRAAx] entry G one ≐ coeffScalar q F R S (primitiveSeed q))
    (commG : Γ ⊢[PRAAx] commuteRows q F R S d f G)
    (hH : Γ ⊢[PRAAx] jetVanish q F (succ d) H one) (H1 : Γ ⊢[PRAAx] entry H one ≐ α)
    (αfix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (αinv : Γ ⊢[PRAAx] coeffMul q F R S α w ≐ coeffUnit q F R S)
    (αfrob : Γ ⊢[PRAAx] coeffPower q F R S α q ≐ coeffScale q F (pred q) α)
    (htwo : Γ ⊢[PRAAx] neg (dvd q (pred q + pred q * one)))
    (commH : Γ ⊢[PRAAx] commuteRows q F R S d f H)
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) f m) (hm1 : Γ ⊢[PRAAx] le one m)
    (hmQ : Γ ⊢[PRAAx] lt m (q * q)) (hmd : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry f m ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq.andE₁
  have hM := Common.pos_of_one_le pos
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hmd
  have fixm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry f m) ≐ entry f m :=
    (jet_act_at _ _ _ _ _ _ _ _ hmN).eqSymm.eqTrans (entry_congr fix (.eqRefl m))
  let j := quo m q
  have split := (div_mod_at (x := m) hM).andE₁
  have hjq : Γ ⊢[PRAAx] lt j q := Division.quo_lt_of_lt_mul hM hmQ
  ipra_cases (zero_or_succ (rem m q)) as [z,s] with
    [hq,hF,hR,hd,fixm,away,hG,G1,commG,hH,H1,αfix,αinv,αfrob,htwo,commH,hv,hm1,hmd,hmN,split,hjq,pos]
  · have hmj : _ ⊢[PRAAx] m ≐ j * q :=
      split.eqTrans ((congrAdd (.eqRefl _) z).eqTrans ((add_zero _).eqTrans (mul_comm _ _)))
    have j1 : ((rem m q ≐ zero) :: Γ) ⊢[PRAAx] le one j := by
      refine .orE (zero_or_succ j) ?_ (Common.one_le_of_pos Prf.hyp0)
      have m0 : ((j ≐ zero) :: (rem m q ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero :=
        hmj.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl q)).eqTrans (zero_mul q))
      exact lt_zero_absurd _ (le_congr (.eqRefl _) m0 hm1.wk)
    ipra_cases (lt_or_le j two) as [small,big] with
      [hq,hF,hR,hd,fixm,away,hG,G1,commG,hH,H1,αfix,αinv,αfrob,htwo,commH,hv,hm1,hmd,hmj,j1,hjq]
    · have e1 : _ ⊢[PRAAx] j ≐ one := le_antisymm (Common.le_of_lt_succ small) j1
      have hmq : _ ⊢[PRAAx] m ≐ q := hmj.eqTrans ((congrMul e1 (.eqRefl q)).eqTrans (one_mul q))
      exact frobenius_row_zero q F R S d f H α w m hq hF hR hd fixm hv hH H1 αfix αinv αfrob htwo
        commH hm1 hmd hmq
    · exact primitive_row_zero q F R S d f G m j hq hF hR hd fixm hv hG G1 commG hm1 hmd hmj big hjq
  · have nd : _ ⊢[PRAAx] neg (dvd q m) := .impI (succ_ne_zero (s.wk.eqSymm.eqTrans Prf.hyp0))
    exact rows_away_at q F (succ d) f m away hmN nd

/-- The multiplication series of a prime vanishes below the square of the prime. -/
theorem prime_square_vanish (q F R S d f G H α w : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) f ≐ f)
    (f0 : Γ ⊢[PRAAx] jetVanish q F (succ d) f one)
    (away : Γ ⊢[PRAAx] rowsAway q F (succ d) f)
    (hG : Γ ⊢[PRAAx] jetVanish q F (succ d) G one)
    (G1 : Γ ⊢[PRAAx] entry G one ≐ coeffScalar q F R S (primitiveSeed q))
    (commG : Γ ⊢[PRAAx] commuteRows q F R S d f G)
    (hH : Γ ⊢[PRAAx] jetVanish q F (succ d) H one) (H1 : Γ ⊢[PRAAx] entry H one ≐ α)
    (αfix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (αinv : Γ ⊢[PRAAx] coeffMul q F R S α w ≐ coeffUnit q F R S)
    (αfrob : Γ ⊢[PRAAx] coeffPower q F R S α q ≐ coeffScale q F (pred q) α)
    (htwo : Γ ⊢[PRAAx] neg (dvd q (pred q + pred q * one)))
    (commH : Γ ⊢[PRAAx] commuteRows q F R S d f H)
    (size : Γ ⊢[PRAAx] le (q * q) (succ d)) :
    Γ ⊢[PRAAx] jetVanish q F (succ d) f (q * q) := by
  have pos := le_trans Common.one_le_two hq.andE₁
  have sq : Γ ⊢[PRAAx] q * q ≐ succ (pred (q * q)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ pos pos)
  have through : Γ ⊢[PRAAx] sameThrough f (jetZero q F (succ d)) (pred (q * q)) := by
    refine same_through_induct _ _ _ ?_ ?_
    · have z := jet_vanish_at _ _ _ _ _ _ f0 (Common.lt_succ_of_le (zero_le d)) (le_refl _)
      exact z.eqTrans (jet_zero_at _ _ _ _ (Common.lt_succ_of_le (zero_le d))).eqSymm
    · ipra_enter [hi,hs] with [hq,hF,hR,hd,fix,away,hG,G1,commG,hH,H1,αfix,αinv,αfrob,htwo,commH,
        size,sq] using [subst_sameThrough,subst_jetZero,subst_entry,subst_jetVanish,subst_jetAct,
        subst_coeffUnit,subst_rowsAway,subst_commuteRows,subst_coeffScalar,subst_primitiveSeed,
        subst_coeffMul,subst_coeffPower,subst_coeffScale,subst_prime,pw,dvd,
        ConciseIPRA.PTm.subst_succ]
      ipra_scope i sh Δ shifting [q,F,R,S,d,f,G,H,α,w]
      have hv := vanish_of_same_through _ _ _ _ _ hs
      have hmQ : Δ ⊢[PRAAx] lt (succ i) (q' * q') :=
        le_congr (.eqRefl _) sq.eqSymm (Common.succ_le_succ hi)
      have hmd : Δ ⊢[PRAAx] le (succ i) d' := Common.le_of_lt_succ (lt_of_lt_of_le hmQ size)
      have row := prime_square_row q' F' R' S' d' f' G' H' α' w' (succ i) hq hF hR hd fix away hG G1
        commG hH H1 αfix αinv αfrob htwo commH hv (Common.one_le_succ i) hmQ hmd
      exact row.eqTrans (jet_zero_at _ _ _ _ (Common.lt_succ_of_le hmd)).eqSymm
  exact jet_vanish_mono _ _ _ _ _ _ (vanish_of_same_through _ _ _ _ _ through)
    (le_congr (.eqRefl _) sq (le_refl _))

#print axioms scale_cancel_prime
#print axioms primitive_row_zero
#print axioms frobenius_row_zero
#print axioms prime_square_row
#print axioms prime_square_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
