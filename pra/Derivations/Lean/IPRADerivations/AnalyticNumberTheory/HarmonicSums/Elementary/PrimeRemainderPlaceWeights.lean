import IPRADerivations.Core.Gcd
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Two weights with a common numerator

For `1 ≤ x ≤ N`, use `b` at cutoff `x` and `xb/N` at cutoff `N`.
If `b` is a multiple of `qN`, both weights are positive multiples
of `q` and each cutoff times its weight is exactly `xb`. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights

open_ipra
open LeanProofs.IPRA.Order (lt_of_mul_lt_mul_right mul_lt_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offWeight (x N b : PTm n) : PTm n := quo (x*b) N

def placeWeight (member x N b : PTm n) : PTm n :=
  eqb member one*b+monus one (eqb member one)*offWeight x N b

def placeCutoff (member x N : PTm n) : PTm n :=
  eqb member one*x+monus one (eqb member one)*N

ipra_subst offWeight [subst_ap2, PTm.subst_mul]
ipra_subst placeWeight [subst_eqb, PTm.subst_mul, PTm.subst_add, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
ipra_subst placeCutoff [subst_eqb, PTm.subst_mul, PTm.subst_add, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]

/-- Both original weight values are positive multiples of the
conductor. The off weight makes the long-order division exact. -/
theorem split_weight_bounds (q x N b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (q*N) b) :
    let w := offWeight x N b
    Γ ⊢[PRAAx] dvd q b ⋏ dvd q w ⋏ le one w ⋏ le w b ⋏ N*w ≐ x*b := by
  intro w
  let j := quo b (q*N)
  have h := le_trans hx hN
  have part : Γ ⊢[PRAAx] x*b ≐ N*(q*(x*j)) := by
    ipra_lc 𝔞 x * natEq (factor_of_dvd div)
  have read : Γ ⊢[PRAAx] w ≐ q*(x*j) := Division.quo_eq_mul (Common.pos_of_one_le h) part
  have mul := (congrMul (.eqRefl N) read).eqTrans part.eqSymm
  have Nle : Γ ⊢[PRAAx] le N b := by
    ipra_le 𝔞 N*sl hq + sl (dvd_le_of_pos div (Common.pos_of_one_le hb))
  refine .andI (dvd_trans_all (dvd_mul_all N (dvd_refl q)) div)
    (.andI (dvd_of_multiple read) (.andI ?_ (.andI ?_ mul)))
  · apply Common.mul_cancel_le h
    ipra_le sl Nle + 𝔞 b*sl hx with natEq mul
  · apply Common.mul_cancel_le h
    ipra_le 𝔞 b*sl hN with natEq mul

/-- Read the bounded place selection at an arbitrary object input. -/
theorem place_weight_bounds (member q x N b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (q*N) b) :
    let w := placeWeight member x N b
    let C := placeCutoff member x N
    Γ ⊢[PRAAx] dvd q w ⋏ le one w ⋏ le w b ⋏ C*w ≐ x*b := by
  dsimp only [placeWeight,placeCutoff]
  have both := split_weight_bounds q x N b hq hx hN hb div
  ipra_cases (eq_or_ne member one) as [yes,no] with [both,hb]
  · ipra_rw* [eqb_of_eq yes,monus_self,one_mul,zero_mul,add_zero] using [dvd]
    exact .andI both.andE₁ (.andI hb (.andI (le_refl _) (.eqRefl _)))
  · ipra_rw* [eqb_of_ne no,monus_zero,zero_mul,one_mul,zero_add] using [dvd]
    exact both.andE₂

theorem cutoff_le (member x N : PTm n) (h : Γ ⊢[PRAAx] le x N) :
    Γ ⊢[PRAAx] le (placeCutoff member x N) N := by
  unfold placeCutoff
  ipra_le 𝔞 (eqb member one)*sl h with 𝔞 N*natEq (Common.eqb_compl_add (Γ := Γ) member one)

theorem weight_cap (member Q x N b Y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    Γ ⊢[PRAAx] le Y (N*placeWeight member x N b) := by
  have weights := place_weight_bounds member Q x N b hQ hx hN hb div
  exact le_trans hY (le_congr weights.andE₂.andE₂.andE₂ (.eqRefl _)
    (mul_le_mul_right _ (cutoff_le member x N hN)))

theorem weight_unselected (a x N b : PTm n) (off : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] placeWeight a x N b ≐ offWeight x N b := by
  have miss : Γ ⊢[PRAAx] neg (a ≐ one) := .impI (succ_ne_zero (Prf.hyp0.eqSymm.eqTrans off.wk))
  unfold placeWeight
  ipra_rw [eqb_of_ne miss,monus_zero,zero_mul,one_mul,zero_add]

theorem weight_selected (a x N b : PTm n) (on : Γ ⊢[PRAAx] a ≐ one) :
    Γ ⊢[PRAAx] placeWeight a x N b ≐ b := by
  dsimp only [placeWeight]
  ipra_rw [eqb_of_eq on,monus_self]
  ipra_ring

theorem cuts (a x N : PTm n) (hN : Γ ⊢[PRAAx] le x N) :
    Γ ⊢[PRAAx] le x (placeCutoff a x N) ⋏ le (placeCutoff a x N) N := by
  refine .andI ?_ (cutoff_le a x N hN)
  unfold placeCutoff
  ipra_le 𝔞 (monus one (eqb a one))*sl hN with 𝔞 x*natEq (Common.eqb_compl_add (Γ := Γ) a one)

theorem chain (j x N a b : PTm n) (hj : Γ ⊢[PRAAx] le one j) (hN : Γ ⊢[PRAAx] le x N)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one))
    (h : Γ ⊢[PRAAx] lt (placeCutoff a x N*j) (placeCutoff b x N)) :
    Γ ⊢[PRAAx] a ≐ one ⋏ b ≐ zero ⋏ lt (x*j) N := by
  have gap := lt_of_le_of_lt
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hj)) h
  refine .andI ?_ (.andI ?_ (lt_of_le_of_lt (mul_le_mul_right j (cuts a x N hN).andE₁)
    (lt_of_lt_of_le h (cuts b x N hN).andE₂)))
  · ipra_cases ha as [off,yes] with [gap,hN]
    · have z : (a ≐ zero) :: Γ ⊢[PRAAx] placeCutoff a x N ≐ N := by
        have miss : (a ≐ zero) :: Γ ⊢[PRAAx] neg (a ≐ one) :=
          .impI (succ_ne_zero (Prf.hyp0.eqSymm.eqTrans off.wk))
        unfold placeCutoff
        ipra_rw [eqb_of_ne miss,monus_zero]
        ipra_ring
      exact lt_irrefl N _ (lt_of_lt_of_le (lt_congr z (.eqRefl _) gap) (cuts b x N hN).andE₂)
    · exact yes
  · ipra_cases hb as [off,yes] with [gap,hN]
    · exact off
    · have z : (b ≐ one) :: Γ ⊢[PRAAx] placeCutoff b x N ≐ x := by
        unfold placeCutoff
        ipra_rw [eqb_of_eq yes,monus_self]
        ipra_ring
      exact lt_irrefl x _ (lt_of_le_of_lt (cuts a x N hN).andE₁ (lt_congr (.eqRefl _) z gap))

theorem weight_direction (Q x N b j a c : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hj : Γ ⊢[PRAAx] le one j) (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hc : Γ ⊢[PRAAx] (c ≐ zero) ⋎ (c ≐ one))
    (h : Γ ⊢[PRAAx] lt (j*placeWeight c x N b) (placeWeight a x N b)) :
    Γ ⊢[PRAAx] a ≐ one ⋏ c ≐ zero ⋏ lt (x*j) N := by
  have source := (place_weight_bounds a Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂
  have target := (place_weight_bounds c Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂
  have low := le_trans hx (cuts a x N hN).andE₁
  refine chain j x N a c hj hN ha hc ?_
  exact lt_of_mul_lt_mul_right (lt_congr (mul_assoc _ _ _).eqSymm (source.eqTrans target.eqSymm)
    (mul_lt_mul_left low h))

#print axioms weight_direction
#print axioms weight_cap
#print axioms split_weight_bounds
#print axioms place_weight_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights
