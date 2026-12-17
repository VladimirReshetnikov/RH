import IPRADerivations.Core.Search
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.AlgebraTactics

/-!
# Constructive Extended Nonnegative Rational Valuations in iPRA

General constructive calculus of extended nonnegative rational valuations
$\mathbb{Q}_{\ge 0} \cup \{\infty\}$ inside iPRA (`Prf PRAAx`), outside `GRH/`
with zero `GRH` imports.

Each extended rational code `v : PTm n` has layout `pairT flag (pairT num denPred)`:
- `flag = zero` represents the finite rational `num / (denPred + 1)` (denominator always `≥ 1`),
- `flag ≥ one` represents `∞`.

## Main Definitions & Theorems
- **Section 0 (`valIte`)**: Primitive-recursive conditional branch `valIte` on natural flags.
- **Section 1 (Extended Valuation Codes, Order & Equivalence)**:
  `valFin`, `valInf`, `valZero`, `valOne`, `valNum`, `valDen`, `valIsFin`, `valIsInf`,
  `valLE`, `valLT`, `valEq`, `valLEBool`, `valEqBool`, with full order theory (`valLE_refl`,
  `valLE_trans`, `valLE_total`, `valLE_or_valLT`, `valLT_trans`, cross-multiplication forms
  `valLE_valFin`/`valLT_valFin`/`valEq_valFin`, boolean reflection).
- **Section 2 (Arithmetic & Lattice Operations)**:
  `valAdd`, `valNatMul`, `valMul`, `valMin`, `valMax` (commutativity, associativity, identity,
  monotonicity, strict monotonicity on finite terms, cancellation, `valMin` distribution).
- **Section 3 (Finite Valuation Sums, Splitting & Fubini Swap)**:
  `valSum`, `valSum_congr`, `valSum_mono`, `valSum_lt_of_lt`, `valSum_add`, `valSum_const`,
  `valSum_isFin`, `valSum_mul_left`, `valSum_single_hit`, `valSum_split_at`,
  `valSum_le_add_split`, `valSum_shift_split`, `valSum_swap`.
- **Section 4 (Constructive Bounded `valArgmin`, `valArgmax` & `valFirstLE`)**:
  `valArgmin`, `valArgmin_lt`, `valArgmin_le`, `valArgmin_strict_before`, `valArgmin_avg_le`,
  `valArgmax`, `valArgmax_lt`, `valArgmax_ge`, `valArgmax_avg_ge`,
  `valFirstLE`, `valFirstLE_of_sum_le`, `valFirstLE_of_sum_lt`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Search (mu mu_zero mu_succ search_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Primitive-Recursive Branch Helper -/

/-- Branch on a natural flag `c`: returns `t` when `c = 0` and `f` when `1 ≤ c`. -/
def valIte (c t f : PTm n) : PTm n :=
  monus one (sg c) * t + sg c * f

ipra_subst valIte

theorem valIte_congr {c c' t t' f f' : PTm n}
    (hc : Γ ⊢[PRAAx] c ≐ c') (ht : Γ ⊢[PRAAx] t ≐ t') (hf : Γ ⊢[PRAAx] f ≐ f') :
    Γ ⊢[PRAAx] valIte c t f ≐ valIte c' t' f' := by
  ipra_congr (valIte (var 0) (var 1) (var 2) : PTm 3) with [hc, ht, hf]

theorem valIte_zero {c : PTm n} (t f : PTm n) (hc : Γ ⊢[PRAAx] c ≐ zero) :
    Γ ⊢[PRAAx] valIte c t f ≐ t := by
  have hsg : Γ ⊢[PRAAx] sg c ≐ zero := (Common.congrSg hc).eqTrans sg_zero
  unfold valIte
  exact (congrAdd (congrMul (Common.monus_one_of_zero hsg) (.eqRefl t))
    (congrMul hsg (.eqRefl f))).eqTrans
    ((congrAdd (one_mul t) (zero_mul f)).eqTrans (add_zero t))

theorem valIte_pos {c : PTm n} (t f : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] valIte c t f ≐ f := by
  have hsg : Γ ⊢[PRAAx] sg c ≐ one := Common.sg_of_one_le hc
  unfold valIte
  exact (congrAdd (congrMul ((congrMonus (.eqRefl one) hsg).eqTrans (monus_self one)) (.eqRefl t))
    (congrMul hsg (.eqRefl f))).eqTrans
    ((congrAdd (zero_mul t) (one_mul f)).eqTrans (zero_add f))

private theorem erv_add_lt_le {a₁ b₁ a₂ b₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] lt a₁ b₁) (h₂ : Γ ⊢[PRAAx] le a₂ b₂) :
    Γ ⊢[PRAAx] lt (a₁ + a₂) (b₁ + b₂) :=
  le_congr (succ_add a₁ a₂) (.eqRefl _) (Common.add_le_add h₁ h₂)

private theorem erv_add_le_lt {a₁ b₁ a₂ b₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] le a₁ b₁) (h₂ : Γ ⊢[PRAAx] lt a₂ b₂) :
    Γ ⊢[PRAAx] lt (a₁ + a₂) (b₁ + b₂) :=
  lt_congr (add_comm a₂ a₁) (add_comm b₂ b₁) (erv_add_lt_le h₂ h₁)

/-! ## Section 1: Extended Valuation Codes, Order & Equivalence -/

/-- Finite valuation `num / den` (when `1 ≤ den`). -/
def valFin (num den : PTm n) : PTm n :=
  pairT zero (pairT num (pred den))

/-- Infinite valuation `∞`. -/
def valInf : PTm n :=
  pairT one (pairT zero zero)

/-- Zero valuation `0 / 1`. -/
def valZero : PTm n :=
  valFin zero one

/-- Unit valuation `1 / 1`. -/
def valOne : PTm n :=
  valFin one one

/-- Decoded numerator of a valuation code. -/
def valNum (v : PTm n) : PTm n :=
  fstT (sndT v)

/-- Decoded positive denominator `≥ 1` of a valuation code. -/
def valDen (v : PTm n) : PTm n :=
  succ (sndT (sndT v))

/-- Formula asserting that `v` is finite. -/
def valIsFin (v : PTm n) : Fm PTm n :=
  fstT v ≐ zero

/-- Formula asserting that `v` is `∞`. -/
def valIsInf (v : PTm n) : Fm PTm n :=
  le one (fstT v)

ipra_subst valFin [PTm.subst_pred]
ipra_subst valInf
ipra_subst valZero [subst_valFin]
ipra_subst valOne [subst_valFin]
ipra_subst valNum
ipra_subst valDen [PTm.subst_succ]
ipra_subst valIsFin
ipra_subst valIsInf

/-- Order `u ≤ v` on `ℚ≥0 ∪ {∞}`. -/
def valLE (u v : PTm n) : Fm PTm n :=
  valIsInf v ⋎ (valIsFin u ⋏ (valIsFin v ⋏ le (valNum u * valDen v) (valNum v * valDen u)))

/-- Strict order `u < v` on `ℚ≥0 ∪ {∞}`. -/
def valLT (u v : PTm n) : Fm PTm n :=
  valIsFin u ⋏ (valIsInf v ⋎ (valIsFin v ⋏ lt (valNum u * valDen v) (valNum v * valDen u)))

/-- Rational equivalence `u = v` on `ℚ≥0 ∪ {∞}`. -/
def valEq (u v : PTm n) : Fm PTm n :=
  valLE u v ⋏ valLE v u

/-- Decision flag: `0` when `u ≤ v`, `1` when `v < u`. -/
def valLEBool (u v : PTm n) : PTm n :=
  monus one (sg (fstT v)) * sg (fstT u + monus (valNum u * valDen v) (valNum v * valDen u))

/-- Equality bit: `0` when `valEq u v`, `1` otherwise. -/
def valEqBool (u v : PTm n) : PTm n :=
  sg (valLEBool u v + valLEBool v u)

ipra_subst valLE [subst_valIsInf, subst_valIsFin, subst_valNum, subst_valDen]
ipra_subst valLT [subst_valIsInf, subst_valIsFin, subst_valNum, subst_valDen]
ipra_subst valEq [subst_valLE]
ipra_subst valLEBool [subst_valNum, subst_valDen]
ipra_subst valEqBool [subst_valLEBool]

theorem valLE_QF (u v : PTm n) : (valLE u v).QF :=
  ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩

theorem valLT_QF (u v : PTm n) : (valLT u v).QF :=
  ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩

theorem valEq_QF (u v : PTm n) : (valEq u v).QF :=
  ⟨valLE_QF u v, valLE_QF v u⟩

theorem valDen_pos (v : PTm n) : Γ ⊢[PRAAx] le one (valDen v) :=
  Common.one_le_succ _

private theorem erv_one_le_mul {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) :=
  Common.one_le_mul a b ha hb

private theorem erv_one_le_monus_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one (monus b a) :=
  Common.one_le_monus_of_lt a b h

private theorem erv_subst_up_shift {m k : ℕ} (σ : Fin m → PTm k) (t : PTm m) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) t) =
      Syn.subst (fun i => var i.succ) (Syn.subst σ t) := by
  change Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t)
  rw [Syn.subst_shift, Syn.shift_subst]; simp

private theorem erv_subst_inst_shift {m : ℕ} (a : PTm m) (t : PTm m) :
    Syn.subst (Syn.inst a) (Syn.subst (fun i => var i.succ) t) = t :=
  Syn.subst_inst_shift a t

theorem valFin_isFin (num den : PTm n) : Γ ⊢[PRAAx] valIsFin (valFin num den) :=
  fst_pair zero _

theorem valFin_num (num den : PTm n) : Γ ⊢[PRAAx] valNum (valFin num den) ≐ num :=
  (congrFst (snd_pair zero _)).eqTrans (fst_pair num (pred den))

theorem valFin_den (num : PTm n) {den : PTm n} (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] valDen (valFin num den) ≐ den :=
  (congrSucc ((congrSnd (snd_pair zero _)).eqTrans (snd_pair num (pred den)))).eqTrans
    (Common.pos_of_one_le hd).eqSymm

theorem valInf_isInf : Γ ⊢[PRAAx] valIsInf (valInf : PTm n) :=
  le_congr (.eqRefl one) (fst_pair one _).eqSymm (le_refl one)

theorem valZero_isFin : Γ ⊢[PRAAx] valIsFin (valZero : PTm n) :=
  valFin_isFin zero one

theorem valZero_num : Γ ⊢[PRAAx] valNum (valZero : PTm n) ≐ zero :=
  valFin_num zero one

theorem valZero_den : Γ ⊢[PRAAx] valDen (valZero : PTm n) ≐ one :=
  valFin_den zero (le_refl one)

theorem valOne_isFin : Γ ⊢[PRAAx] valIsFin (valOne : PTm n) :=
  valFin_isFin one one

theorem valOne_num : Γ ⊢[PRAAx] valNum (valOne : PTm n) ≐ one :=
  valFin_num one one

theorem valOne_den : Γ ⊢[PRAAx] valDen (valOne : PTm n) ≐ one :=
  valFin_den one (le_refl one)

theorem valIsFin_or_valIsInf (v : PTm n) : Γ ⊢[PRAAx] valIsFin v ⋎ valIsInf v :=
  .orE (zero_or_succ (fstT v)) (.orI₁ Prf.hyp0) (.orI₂ (Order.zero_lt_of_eq_succ Prf.hyp0))

theorem valIsFin_and_valIsInf_absurd {v : PTm n}
    (hf : Γ ⊢[PRAAx] valIsFin v) (hi : Γ ⊢[PRAAx] valIsInf v) :
    Γ ⊢[PRAAx] Fm.bot :=
  lt_irrefl zero Fm.bot (le_congr (.eqRefl one) hf hi)

theorem valIsFin_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] valIsFin u ⟶ valIsFin v :=
  .impI ((congrFst h.wk).eqSymm.eqTrans Prf.hyp0)

theorem valIsInf_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] valIsInf u ⟶ valIsInf v :=
  .impI (le_congr (.eqRefl one) (congrFst h.wk) Prf.hyp0)

theorem valLE_refl (v : PTm n) : Γ ⊢[PRAAx] valLE v v :=
  .orE (valIsFin_or_valIsInf v)
    (.orI₂ (.andI Prf.hyp0 (.andI Prf.hyp0 (le_refl _))))
    (.orI₁ Prf.hyp0)

theorem valLE_inf_right (u : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] valIsInf v) :
    Γ ⊢[PRAAx] valLE u v :=
  .orI₁ hv

theorem valLE_zero_left (v : PTm n) : Γ ⊢[PRAAx] valLE valZero v :=
  .orE (valIsFin_or_valIsInf v)
    (.orI₂ (.andI valZero_isFin.wk (.andI Prf.hyp0
      (le_congr ((congrMul valZero_num.wk (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
        (.eqRefl _) (zero_le _)))))
    (.orI₁ Prf.hyp0)

theorem valIsFin_of_valLE_fin {u v : PTm n}
    (hle : Γ ⊢[PRAAx] valLE u v) (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valIsFin u :=
  .orE hle (.botE _ (valIsFin_and_valIsInf_absurd hv.wk Prf.hyp0)) Prf.hyp0.andE₁

theorem valIsFin_of_valLT {u v : PTm n} (hlt : Γ ⊢[PRAAx] valLT u v) :
    Γ ⊢[PRAAx] valIsFin u :=
  hlt.andE₁

theorem valIsInf_of_inf_valLE {u v : PTm n}
    (hu : Γ ⊢[PRAAx] valIsInf u) (hle : Γ ⊢[PRAAx] valLE u v) :
    Γ ⊢[PRAAx] valIsInf v :=
  .orE hle Prf.hyp0 (.botE _ (valIsFin_and_valIsInf_absurd Prf.hyp0.andE₁ hu.wk))

theorem valLE_trans {u v w : PTm n}
    (h₁ : Γ ⊢[PRAAx] valLE u v) (h₂ : Γ ⊢[PRAAx] valLE v w) :
    Γ ⊢[PRAAx] valLE u w := by
  ipra_cases h₂ as [hw_inf, hvw_fin] with [h₁]
  · exact .orI₁ hw_inf
  · ipra_obtain ⟨hv_fin, ⟨hw_fin, hvw⟩⟩ := hvw_fin
    ipra_cases h₁ as [hv_inf, huv_fin] with [hv_fin, hw_fin, hvw]
    · exact .botE _ (valIsFin_and_valIsInf_absurd hv_fin hv_inf)
    · ipra_obtain ⟨hu_fin, ⟨_, huv⟩⟩ := huv_fin
      have h_mul1 := mul_le_mul_right (valDen w) huv
      have h_mul2 := mul_le_mul_left (valDen u) hvw
      have h_step1 : _ ⊢[PRAAx] le (valDen v * (valNum u * valDen w)) (valDen u * (valNum v * valDen w)) :=
        le_congr (by ipra_ring) (by ipra_ring) h_mul1
      have h_step2 : _ ⊢[PRAAx] le (valDen u * (valNum v * valDen w)) (valDen v * (valNum w * valDen u)) :=
        le_congr (.eqRefl _) (by ipra_ring) h_mul2
      have h_chain : _ ⊢[PRAAx] le (valDen v * (valNum u * valDen w)) (valDen v * (valNum w * valDen u)) :=
        le_trans h_step1 h_step2
      exact .orI₂ (.andI hu_fin (.andI hw_fin (Common.mul_cancel_le (valDen_pos v) h_chain)))

theorem valLE_of_valLT {u v : PTm n} (hlt : Γ ⊢[PRAAx] valLT u v) :
    Γ ⊢[PRAAx] valLE u v :=
  .orE hlt.andE₂ (.orI₁ Prf.hyp0)
    (.orI₂ (.andI hlt.wk.andE₁ (.andI Prf.hyp0.andE₁ (le_of_lt Prf.hyp0.andE₂))))

theorem valLE_or_valLT (u v : PTm n) : Γ ⊢[PRAAx] valLE u v ⋎ valLT v u := by
  ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf]
  · ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hu_fin]
    · ipra_cases (lt_or_le (valNum v * valDen u) (valNum u * valDen v)) as [hlt, hle] with [hu_fin, hv_fin]
      · exact .orI₂ (.andI hv_fin (.orI₂ (.andI hu_fin hlt)))
      · exact .orI₁ (.orI₂ (.andI hu_fin (.andI hv_fin hle)))
    · exact .orI₁ (.orI₁ hv_inf)
  · ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hu_inf]
    · exact .orI₂ (.andI hv_fin (.orI₁ hu_inf))
    · exact .orI₁ (.orI₁ hv_inf)

theorem valLE_total (u v : PTm n) : Γ ⊢[PRAAx] valLE u v ⋎ valLE v u :=
  .orE (valLE_or_valLT u v) (.orI₁ Prf.hyp0) (.orI₂ (valLE_of_valLT Prf.hyp0))

theorem valLT_of_le_of_lt {u v w : PTm n}
    (hle : Γ ⊢[PRAAx] valLE u v) (hlt : Γ ⊢[PRAAx] valLT v w) :
    Γ ⊢[PRAAx] valLT u w := by
  have hv_fin : Γ ⊢[PRAAx] valIsFin v := valIsFin_of_valLT hlt
  have hu_fin : Γ ⊢[PRAAx] valIsFin u := valIsFin_of_valLE_fin hle hv_fin
  have huv : Γ ⊢[PRAAx] le (valNum u * valDen v) (valNum v * valDen u) :=
    .orE hle (.botE _ (valIsFin_and_valIsInf_absurd hv_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
  refine .andI hu_fin ?_
  ipra_cases hlt.andE₂ as [hw_inf, hvw_fin] with [huv]
  · exact .orI₁ hw_inf
  · ipra_obtain ⟨hw_fin, hvw⟩ := hvw_fin
    have h_mul1 := mul_le_mul_right (valDen w) huv
    have h_mul2 := Order.mul_lt_mul_left (valDen_pos u) hvw
    have h_step1 : _ ⊢[PRAAx] le (valDen v * (valNum u * valDen w)) (valDen u * (valNum v * valDen w)) :=
      le_congr (by ipra_ring) (by ipra_ring) h_mul1
    have h_step2 : _ ⊢[PRAAx] lt (valDen u * (valNum v * valDen w)) (valDen v * (valNum w * valDen u)) :=
      lt_congr (.eqRefl _) (by ipra_ring) h_mul2
    have h_chain : _ ⊢[PRAAx] lt (valDen v * (valNum u * valDen w)) (valDen v * (valNum w * valDen u)) :=
      lt_of_le_of_lt h_step1 h_step2
    exact .orI₂ (.andI hw_fin (Order.lt_of_mul_lt_mul_left h_chain))

theorem valLT_of_lt_of_le {u v w : PTm n}
    (hlt : Γ ⊢[PRAAx] valLT u v) (hle : Γ ⊢[PRAAx] valLE v w) :
    Γ ⊢[PRAAx] valLT u w := by
  refine .andI hlt.andE₁ ?_
  ipra_cases hle as [hw_inf, hvw_fin] with [hlt]
  · exact .orI₁ hw_inf
  · ipra_obtain ⟨hv_fin, ⟨hw_fin, hvw⟩⟩ := hvw_fin
    ipra_cases hlt.andE₂ as [hv_inf, huv_fin] with [hv_fin, hw_fin, hvw]
    · exact .botE _ (valIsFin_and_valIsInf_absurd hv_fin hv_inf)
    · ipra_obtain ⟨_, huv⟩ := huv_fin
      have h_mul1 := Order.mul_lt_mul_right (valDen_pos w) huv
      have h_mul2 := mul_le_mul_left (valDen u) hvw
      have h_step1 : _ ⊢[PRAAx] lt (valDen v * (valNum u * valDen w)) (valDen u * (valNum v * valDen w)) :=
        lt_congr (by ipra_ring) (by ipra_ring) h_mul1
      have h_step2 : _ ⊢[PRAAx] le (valDen u * (valNum v * valDen w)) (valDen v * (valNum w * valDen u)) :=
        le_congr (.eqRefl _) (by ipra_ring) h_mul2
      have h_chain : _ ⊢[PRAAx] lt (valDen v * (valNum u * valDen w)) (valDen v * (valNum w * valDen u)) :=
        lt_of_lt_of_le h_step1 h_step2
      exact .orI₂ (.andI hw_fin (Order.lt_of_mul_lt_mul_left h_chain))

theorem valLT_trans {u v w : PTm n}
    (h₁ : Γ ⊢[PRAAx] valLT u v) (h₂ : Γ ⊢[PRAAx] valLT v w) :
    Γ ⊢[PRAAx] valLT u w :=
  valLT_of_lt_of_le h₁ (valLE_of_valLT h₂)

theorem valLE_and_valLT_absurd {u v : PTm n}
    (hle : Γ ⊢[PRAAx] valLE u v) (hlt : Γ ⊢[PRAAx] valLT v u) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hv_fin : Γ ⊢[PRAAx] valIsFin v := valIsFin_of_valLT hlt
  have hu_fin : Γ ⊢[PRAAx] valIsFin u := valIsFin_of_valLE_fin hle hv_fin
  have h1 : Γ ⊢[PRAAx] le (valNum u * valDen v) (valNum v * valDen u) :=
    .orE hle (.botE _ (valIsFin_and_valIsInf_absurd hv_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
  have h2 : Γ ⊢[PRAAx] lt (valNum v * valDen u) (valNum u * valDen v) :=
    .orE hlt.andE₂ (.botE _ (valIsFin_and_valIsInf_absurd hu_fin.wk Prf.hyp0)) Prf.hyp0.andE₂
  exact lt_irrefl _ Fm.bot (lt_of_lt_of_le h2 h1)

theorem valEq_refl (v : PTm n) : Γ ⊢[PRAAx] valEq v v :=
  .andI (valLE_refl v) (valLE_refl v)

theorem valEq_symm {u v : PTm n} (h : Γ ⊢[PRAAx] valEq u v) : Γ ⊢[PRAAx] valEq v u :=
  .andI h.andE₂ h.andE₁

theorem valEq_trans {u v w : PTm n}
    (h₁ : Γ ⊢[PRAAx] valEq u v) (h₂ : Γ ⊢[PRAAx] valEq v w) :
    Γ ⊢[PRAAx] valEq u w :=
  .andI (valLE_trans h₁.andE₁ h₂.andE₁) (valLE_trans h₂.andE₂ h₁.andE₂)

theorem valLE_congr {u u' v v' : PTm n}
    (hu : Γ ⊢[PRAAx] valEq u u') (hv : Γ ⊢[PRAAx] valEq v v')
    (h : Γ ⊢[PRAAx] valLE u v) : Γ ⊢[PRAAx] valLE u' v' :=
  valLE_trans hu.andE₂ (valLE_trans h hv.andE₁)

theorem valLT_congr {u u' v v' : PTm n}
    (hu : Γ ⊢[PRAAx] valEq u u') (hv : Γ ⊢[PRAAx] valEq v v')
    (h : Γ ⊢[PRAAx] valLT u v) : Γ ⊢[PRAAx] valLT u' v' :=
  valLT_of_le_of_lt hu.andE₂ (valLT_of_lt_of_le h hv.andE₁)

theorem valEq_of_eq {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) : Γ ⊢[PRAAx] valEq u v := by
  have h1 : Γ ⊢[PRAAx] valLE u v := by
    ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf] with [h]
    · have hv_fin := (valIsFin_congr h).impE hu_fin
      have hnum : _ ⊢[PRAAx] valNum u ≐ valNum v := congrFst (congrSnd h)
      have hden : _ ⊢[PRAAx] valDen v ≐ valDen u := congrSucc (congrSnd (congrSnd h.eqSymm))
      exact .orI₂ (.andI hu_fin (.andI hv_fin
        (le_congr (congrMul hnum (.eqRefl (valDen v))).eqSymm
          (congrMul (.eqRefl (valNum v)) hden)
          (le_refl (valNum v * valDen v)))))
    · exact .orI₁ ((valIsInf_congr h).impE hu_inf)
  have h2 : Γ ⊢[PRAAx] valLE v u := by
    ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf] with [h]
    · have hv_fin := (valIsFin_congr h).impE hu_fin
      have hnum : _ ⊢[PRAAx] valNum u ≐ valNum v := congrFst (congrSnd h)
      have hden : _ ⊢[PRAAx] valDen v ≐ valDen u := congrSucc (congrSnd (congrSnd h.eqSymm))
      exact .orI₂ (.andI hv_fin (.andI hu_fin
        (le_congr (congrMul (.eqRefl (valNum v)) hden)
          (congrMul hnum (.eqRefl (valDen v))).eqSymm
          (le_refl (valNum v * valDen v)))))
    · exact .orI₁ hu_inf
  exact .andI h1 h2

theorem valEq_inf_of_isInf {u : PTm n} (hu : Γ ⊢[PRAAx] valIsInf u) :
    Γ ⊢[PRAAx] valEq u valInf :=
  .andI (valLE_inf_right u valInf_isInf) (valLE_inf_right valInf hu)

theorem valLE_valFin (a₁ d₁ a₂ d₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one d₁) (hd₂ : Γ ⊢[PRAAx] le one d₂)
    (h : Γ ⊢[PRAAx] le (a₁ * d₂) (a₂ * d₁)) :
    Γ ⊢[PRAAx] valLE (valFin a₁ d₁) (valFin a₂ d₂) :=
  .orI₂ (.andI (valFin_isFin a₁ d₁) (.andI (valFin_isFin a₂ d₂)
    (le_congr (congrMul (valFin_num a₁ d₁) (valFin_den a₂ hd₂)).eqSymm
      (congrMul (valFin_num a₂ d₂) (valFin_den a₁ hd₁)).eqSymm h)))

theorem valLE_valFin_elim {a₁ d₁ a₂ d₂ : PTm n}
    (hd₁ : Γ ⊢[PRAAx] le one d₁) (hd₂ : Γ ⊢[PRAAx] le one d₂)
    (h : Γ ⊢[PRAAx] valLE (valFin a₁ d₁) (valFin a₂ d₂)) :
    Γ ⊢[PRAAx] le (a₁ * d₂) (a₂ * d₁) :=
  .orE h (.botE _ (valIsFin_and_valIsInf_absurd (valFin_isFin a₂ d₂).wk Prf.hyp0))
    (le_congr (congrMul (valFin_num a₁ d₁).wk (valFin_den a₂ hd₂).wk)
      (congrMul (valFin_num a₂ d₂).wk (valFin_den a₁ hd₁).wk) Prf.hyp0.andE₂.andE₂)

theorem valLT_valFin (a₁ d₁ a₂ d₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one d₁) (hd₂ : Γ ⊢[PRAAx] le one d₂)
    (h : Γ ⊢[PRAAx] lt (a₁ * d₂) (a₂ * d₁)) :
    Γ ⊢[PRAAx] valLT (valFin a₁ d₁) (valFin a₂ d₂) :=
  .andI (valFin_isFin a₁ d₁) (.orI₂ (.andI (valFin_isFin a₂ d₂)
    (lt_congr (congrMul (valFin_num a₁ d₁) (valFin_den a₂ hd₂)).eqSymm
      (congrMul (valFin_num a₂ d₂) (valFin_den a₁ hd₁)).eqSymm h)))

theorem valLT_valFin_elim {a₁ d₁ a₂ d₂ : PTm n}
    (hd₁ : Γ ⊢[PRAAx] le one d₁) (hd₂ : Γ ⊢[PRAAx] le one d₂)
    (h : Γ ⊢[PRAAx] valLT (valFin a₁ d₁) (valFin a₂ d₂)) :
    Γ ⊢[PRAAx] lt (a₁ * d₂) (a₂ * d₁) :=
  .orE h.andE₂ (.botE _ (valIsFin_and_valIsInf_absurd (valFin_isFin a₂ d₂).wk Prf.hyp0))
    (lt_congr (congrMul (valFin_num a₁ d₁).wk (valFin_den a₂ hd₂).wk)
      (congrMul (valFin_num a₂ d₂).wk (valFin_den a₁ hd₁).wk) Prf.hyp0.andE₂)

theorem valEq_valFin (a₁ d₁ a₂ d₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one d₁) (hd₂ : Γ ⊢[PRAAx] le one d₂)
    (h : Γ ⊢[PRAAx] a₁ * d₂ ≐ a₂ * d₁) :
    Γ ⊢[PRAAx] valEq (valFin a₁ d₁) (valFin a₂ d₂) :=
  .andI
    (valLE_valFin a₁ d₁ a₂ d₂ hd₁ hd₂ (le_congr (.eqRefl _) h (le_refl _)))
    (valLE_valFin a₂ d₂ a₁ d₁ hd₂ hd₁ (le_congr (.eqRefl _) h.eqSymm (le_refl _)))

theorem valLEBool_zero_of_le {u v : PTm n} (h : Γ ⊢[PRAAx] valLE u v) :
    Γ ⊢[PRAAx] valLEBool u v ≐ zero := by
  unfold valLEBool
  ipra_cases h as [hv_inf, hfin]
  · have hsg := Common.sg_of_one_le hv_inf
    exact (congrMul ((congrMonus (.eqRefl one) hsg).eqTrans (monus_self one)) (.eqRefl _)).eqTrans
      (zero_mul _)
  · ipra_obtain ⟨hfu, ⟨_, hle⟩⟩ := hfin
    have hsg := (Common.congrSg ((congrAdd hfu hle).eqTrans (add_zero zero))).eqTrans sg_zero
    exact (congrMul (.eqRefl _) hsg).eqTrans (mul_zero _)

theorem valLEBool_one_of_lt {u v : PTm n} (h : Γ ⊢[PRAAx] valLT v u) :
    Γ ⊢[PRAAx] valLEBool u v ≐ one := by
  unfold valLEBool
  have hfv := h.andE₁
  have hmon1 : Γ ⊢[PRAAx] monus one (sg (fstT v)) ≐ one :=
    Common.monus_one_of_zero ((Common.congrSg hfv).eqTrans sg_zero)
  ipra_cases h.andE₂ as [hu_inf, hfin] with [hmon1]
  · have hsg := Common.sg_of_one_le
      (le_trans hu_inf (le_add_right (fstT u) (monus (valNum u * valDen v) (valNum v * valDen u))))
    exact (congrMul hmon1 hsg).eqTrans (one_mul one)
  · ipra_obtain ⟨_, hlt⟩ := hfin
    have hpos := erv_one_le_monus_of_lt hlt
    have hsg := Common.sg_of_one_le (le_trans hpos (le_add_left (monus (valNum u * valDen v) (valNum v * valDen u)) (fstT u)))
    exact (congrMul hmon1 hsg).eqTrans (one_mul one)

theorem valLEBool_zero_or_one (u v : PTm n) :
    Γ ⊢[PRAAx] (valLEBool u v ≐ zero) ⋎ (valLEBool u v ≐ one) :=
  .orE (valLE_or_valLT u v)
    (.orI₁ (valLEBool_zero_of_le Prf.hyp0))
    (.orI₂ (valLEBool_one_of_lt Prf.hyp0))

theorem valLE_of_valLEBool_zero {u v : PTm n} (h : Γ ⊢[PRAAx] valLEBool u v ≐ zero) :
    Γ ⊢[PRAAx] valLE u v :=
  .orE (valLE_or_valLT u v) Prf.hyp0
    (succ_ne_zero' _ ((valLEBool_one_of_lt Prf.hyp0).eqSymm.eqTrans h.wk))

theorem valLT_of_valLEBool_pos {u v : PTm n} (h : Γ ⊢[PRAAx] le one (valLEBool u v)) :
    Γ ⊢[PRAAx] valLT v u :=
  .orE (valLE_or_valLT u v)
    (.botE _ (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) (valLEBool_zero_of_le Prf.hyp0) h.wk)))
    Prf.hyp0

theorem valEqBool_zero_of_eq {u v : PTm n} (h : Γ ⊢[PRAAx] valEq u v) :
    Γ ⊢[PRAAx] valEqBool u v ≐ zero := by
  unfold valEqBool
  exact (Common.congrSg ((congrAdd (valLEBool_zero_of_le h.andE₁)
    (valLEBool_zero_of_le h.andE₂)).eqTrans (zero_add zero))).eqTrans sg_zero

theorem valEqBool_one_of_ne {u v : PTm n} (h : Γ ⊢[PRAAx] neg (valEq u v)) :
    Γ ⊢[PRAAx] valEqBool u v ≐ one := by
  unfold valEqBool
  ipra_cases (valLEBool_zero_or_one u v) as [huv0, huv1] with [h]
  · ipra_cases (valLEBool_zero_or_one v u) as [hvu0, hvu1] with [h, huv0]
    · exact .botE _ (.impE h (.andI (valLE_of_valLEBool_zero huv0) (valLE_of_valLEBool_zero hvu0)))
    · exact (Common.congrSg ((congrAdd huv0 hvu1).eqTrans (zero_add one))).eqTrans (sg_succ zero)
  · exact Common.sg_of_one_le
      (le_trans (le_congr (.eqRefl one) huv1.eqSymm (le_refl one)) (le_add_right (valLEBool u v) (valLEBool v u)))

private theorem add_valLEBool_zero_of_sg_zero {u v : PTm n} (h : Γ ⊢[PRAAx] valEqBool u v ≐ zero) :
    Γ ⊢[PRAAx] valLEBool u v + valLEBool v u ≐ zero := by
  unfold valEqBool at h
  ipra_cases (zero_or_succ (valLEBool u v + valLEBool v u)) as [hs0, hss] with [h]
  · exact hs0
  · exact .botE _ (succ_ne_zero' _ ((sg_succ _).eqSymm.eqTrans ((Common.congrSg hss).eqSymm.eqTrans h)))

theorem valEq_of_valEqBool_zero {u v : PTm n} (h : Γ ⊢[PRAAx] valEqBool u v ≐ zero) :
    Γ ⊢[PRAAx] valEq u v :=
  have hsum := add_valLEBool_zero_of_sg_zero h
  .andI (valLE_of_valLEBool_zero (Common.add_eq_zero_left hsum))
    (valLE_of_valLEBool_zero (Common.add_eq_zero_right hsum))

theorem neg_valEq_of_valEqBool_pos {u v : PTm n} (h : Γ ⊢[PRAAx] le one (valEqBool u v)) :
    Γ ⊢[PRAAx] neg (valEq u v) :=
  .impI (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) (valEqBool_zero_of_eq Prf.hyp0) h.wk))

/-! ## Section 2: Arithmetic & Lattice Operations -/

/-- Addition on `ℚ≥0 ∪ {∞}`. -/
def valAdd (u v : PTm n) : PTm n :=
  valIte (fstT u + fstT v)
    (valFin (valNum u * valDen v + valNum v * valDen u) (valDen u * valDen v))
    valInf

/-- Natural-number scalar multiplication `k · v` on `ℚ≥0 ∪ {∞}` (`0 · ∞ = 0`). -/
def valNatMul (k v : PTm n) : PTm n :=
  valIte k valZero (valIte (fstT v) (valFin (k * valNum v) (valDen v)) valInf)

/-- Multiplication on `ℚ≥0 ∪ {∞}` (`0 · ∞ = ∞`). -/
def valMul (u v : PTm n) : PTm n :=
  valIte (fstT u + fstT v)
    (valFin (valNum u * valNum v) (valDen u * valDen v))
    valInf

/-- Minimum of two extended valuations. -/
def valMin (u v : PTm n) : PTm n :=
  valIte (valLEBool u v) u v

/-- Maximum of two extended valuations. -/
def valMax (u v : PTm n) : PTm n :=
  valIte (valLEBool u v) v u

ipra_subst valAdd [subst_valIte, subst_valFin, subst_valInf, subst_valNum, subst_valDen]
ipra_subst valNatMul [subst_valIte, subst_valZero, subst_valFin, subst_valInf, subst_valNum, subst_valDen]
ipra_subst valMul [subst_valIte, subst_valFin, subst_valInf, subst_valNum, subst_valDen]
ipra_subst valMin [subst_valIte, subst_valLEBool]
ipra_subst valMax [subst_valIte, subst_valLEBool]

private theorem valAdd_fin_eq {u v : PTm n}
    (hu : Γ ⊢[PRAAx] valIsFin u) (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valAdd u v ≐
      valFin (valNum u * valDen v + valNum v * valDen u) (valDen u * valDen v) :=
  valIte_zero _ _ ((congrAdd hu hv).eqTrans (add_zero zero))

theorem valAdd_isFin {u v : PTm n}
    (hu : Γ ⊢[PRAAx] valIsFin u) (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valIsFin (valAdd u v) :=
  .impE (valIsFin_congr (valAdd_fin_eq hu hv).eqSymm) (valFin_isFin _ _)

theorem valAdd_inf_left {u : PTm n} (v : PTm n) (hu : Γ ⊢[PRAAx] valIsInf u) :
    Γ ⊢[PRAAx] valIsInf (valAdd u v) :=
  .impE (valIsInf_congr (valIte_pos _ _ (le_trans hu (le_add_right (fstT u) (fstT v)))).eqSymm)
    valInf_isInf

theorem valAdd_inf_right (u : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] valIsInf v) :
    Γ ⊢[PRAAx] valIsInf (valAdd u v) :=
  .impE (valIsInf_congr (valIte_pos _ _ (le_trans hv (le_add_left (fstT v) (fstT u)))).eqSymm)
    valInf_isInf

theorem valAdd_valFin (a₁ d₁ a₂ d₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one d₁) (hd₂ : Γ ⊢[PRAAx] le one d₂) :
    Γ ⊢[PRAAx] valEq (valAdd (valFin a₁ d₁) (valFin a₂ d₂))
      (valFin (a₁ * d₂ + a₂ * d₁) (d₁ * d₂)) := by
  have he : Γ ⊢[PRAAx] valAdd (valFin a₁ d₁) (valFin a₂ d₂) ≐
      valFin (valNum (valFin a₁ d₁) * valDen (valFin a₂ d₂) + valNum (valFin a₂ d₂) * valDen (valFin a₁ d₁))
        (valDen (valFin a₁ d₁) * valDen (valFin a₂ d₂)) :=
    valAdd_fin_eq (valFin_isFin a₁ d₁) (valFin_isFin a₂ d₂)
  have hnum := congrAdd (congrMul (valFin_num a₁ d₁) (valFin_den a₂ hd₂))
    (congrMul (valFin_num a₂ d₂) (valFin_den a₁ hd₁))
  have hden := congrMul (valFin_den a₁ hd₁) (valFin_den a₂ hd₂)
  exact valEq_of_eq (he.eqTrans (congrPairT (.eqRefl zero) (congrPairT hnum (congrPred hden))))

theorem valAdd_comm (u v : PTm n) : Γ ⊢[PRAAx] valEq (valAdd u v) (valAdd v u) := by
  ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf]
  · ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hu_fin]
    · have h1 := valAdd_fin_eq hu_fin hv_fin
      have h2 := valAdd_fin_eq hv_fin hu_fin
      exact valEq_trans (valEq_of_eq h1)
        (valEq_trans (valEq_of_eq (congrPairT (.eqRefl zero) (congrPairT (add_comm _ _) (congrPred (mul_comm _ _)))))
          (valEq_symm (valEq_of_eq h2)))
    · exact .andI (valLE_inf_right _ (valAdd_inf_left u hv_inf))
        (valLE_inf_right _ (valAdd_inf_right u hv_inf))
  · exact .andI (valLE_inf_right _ (valAdd_inf_right v hu_inf))
      (valLE_inf_right _ (valAdd_inf_left v hu_inf))

theorem valAdd_zero_left (v : PTm n) : Γ ⊢[PRAAx] valEq (valAdd valZero v) v := by
  ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf]
  · have hsum := valAdd_fin_eq valZero_isFin hv_fin
    have hd : (valIsFin v :: Γ) ⊢[PRAAx] le one (valDen (valZero : PTm n) * valDen v) :=
      erv_one_le_mul (valDen_pos valZero) (valDen_pos v)
    have hden_fin := (valFin_den (valNum (valZero : PTm n) * valDen v + valNum v * valDen (valZero : PTm n)) hd).eqTrans
      ((congrMul valZero_den (.eqRefl (valDen v))).eqTrans (one_mul _))
    have hnum_fin := (valFin_num (Γ := (valIsFin v :: Γ)) (valNum (valZero : PTm n) * valDen v + valNum v * valDen (valZero : PTm n))
      (valDen (valZero : PTm n) * valDen v)).eqTrans
      ((congrAdd ((congrMul valZero_num (.eqRefl _)).eqTrans (zero_mul _))
        ((congrMul (.eqRefl _) valZero_den).eqTrans (Common.mul_one_right _))).eqTrans (zero_add _))
    have h_res : (valIsFin v :: Γ) ⊢[PRAAx] valEq (valFin (valNum (valZero : PTm n) * valDen v + valNum v * valDen (valZero : PTm n))
        (valDen (valZero : PTm n) * valDen v)) v :=
      .andI
        (.orI₂ (.andI (valFin_isFin _ _) (.andI hv_fin
          (le_congr (congrMul hnum_fin (.eqRefl _)).eqSymm (congrMul (.eqRefl _) hden_fin).eqSymm (le_refl _)))))
        (.orI₂ (.andI hv_fin (.andI (valFin_isFin _ _)
          (le_congr (congrMul (.eqRefl _) hden_fin).eqSymm (congrMul hnum_fin (.eqRefl _)).eqSymm (le_refl _)))))
    exact valEq_trans (valEq_of_eq hsum) h_res
  · exact .andI (valLE_inf_right _ hv_inf) (valLE_inf_right v (valAdd_inf_right valZero hv_inf))

theorem valAdd_zero_right (v : PTm n) : Γ ⊢[PRAAx] valEq (valAdd v valZero) v :=
  valEq_trans (valAdd_comm v valZero) (valAdd_zero_left v)

theorem valAdd_assoc (u v w : PTm n) :
    Γ ⊢[PRAAx] valEq (valAdd (valAdd u v) w) (valAdd u (valAdd v w)) := by
  ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf]
  · ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hu_fin]
    · ipra_cases (valIsFin_or_valIsInf w) as [hw_fin, hw_inf] with [hu_fin, hv_fin]
      · have huv_fin := valAdd_fin_eq hu_fin hv_fin
        have hvw_fin := valAdd_fin_eq hv_fin hw_fin
        have hduv : (valIsFin w :: valIsFin v :: valIsFin u :: Γ) ⊢[PRAAx]
            le one ((valDen u * valDen v) * valDen w) :=
          erv_one_le_mul (erv_one_le_mul (valDen_pos u) (valDen_pos v)) (valDen_pos w)
        have hdvw : (valIsFin w :: valIsFin v :: valIsFin u :: Γ) ⊢[PRAAx]
            le one (valDen u * (valDen v * valDen w)) :=
          erv_one_le_mul (valDen_pos u) (erv_one_le_mul (valDen_pos v) (valDen_pos w))
        have hnuv_num := (congrFst (congrSnd huv_fin)).eqTrans (valFin_num _ _)
        have hduv_den := (congrSucc (congrSnd (congrSnd huv_fin))).eqTrans
          (valFin_den _ (erv_one_le_mul (valDen_pos u) (valDen_pos v)))
        have hnvw_num := (congrFst (congrSnd hvw_fin)).eqTrans (valFin_num _ _)
        have hdvw_den := (congrSucc (congrSnd (congrSnd hvw_fin))).eqTrans
          (valFin_den _ (erv_one_le_mul (valDen_pos v) (valDen_pos w)))
        have h1eq : _ ⊢[PRAAx] valAdd (valAdd u v) w ≐
            valFin ((valNum u * valDen v + valNum v * valDen u) * valDen w + valNum w * (valDen u * valDen v))
              ((valDen u * valDen v) * valDen w) :=
          (valAdd_fin_eq (valAdd_isFin hu_fin hv_fin) hw_fin).eqTrans
            (congrPairT (.eqRefl zero) (congrPairT
              (congrAdd (congrMul hnuv_num (.eqRefl _)) (congrMul (.eqRefl _) hduv_den))
              (congrPred (congrMul hduv_den (.eqRefl _)))))
        have h2eq : _ ⊢[PRAAx] valAdd u (valAdd v w) ≐
            valFin (valNum u * (valDen v * valDen w) + (valNum v * valDen w + valNum w * valDen v) * valDen u)
              (valDen u * (valDen v * valDen w)) :=
          (valAdd_fin_eq hu_fin (valAdd_isFin hv_fin hw_fin)).eqTrans
            (congrPairT (.eqRefl zero) (congrPairT
              (congrAdd (congrMul (.eqRefl _) hdvw_den) (congrMul hnvw_num (.eqRefl _)))
              (congrPred (congrMul (.eqRefl _) hdvw_den))))
        have hcross : (valIsFin w :: valIsFin v :: valIsFin u :: Γ) ⊢[PRAAx]
            ((valNum u * valDen v + valNum v * valDen u) * valDen w + valNum w * (valDen u * valDen v)) *
              (valDen u * (valDen v * valDen w)) ≐
            (valNum u * (valDen v * valDen w) + (valNum v * valDen w + valNum w * valDen v) * valDen u) *
              ((valDen u * valDen v) * valDen w) := by ipra_ring
        exact valEq_trans (valEq_of_eq h1eq)
          (valEq_trans (valEq_valFin _ _ _ _ hduv hdvw hcross) (valEq_symm (valEq_of_eq h2eq)))
      · exact .andI (valLE_inf_right _ (valAdd_inf_right u (valAdd_inf_right v hw_inf)))
          (valLE_inf_right _ (valAdd_inf_right (valAdd u v) hw_inf))
    · exact .andI (valLE_inf_right _ (valAdd_inf_right u (valAdd_inf_left w hv_inf)))
        (valLE_inf_right _ (valAdd_inf_left w (valAdd_inf_right u hv_inf)))
  · exact .andI (valLE_inf_right _ (valAdd_inf_left (valAdd v w) hu_inf))
      (valLE_inf_right _ (valAdd_inf_left w (valAdd_inf_left v hu_inf)))

theorem valAdd_mono {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valLE u₁ v₁) (h₂ : Γ ⊢[PRAAx] valLE u₂ v₂) :
    Γ ⊢[PRAAx] valLE (valAdd u₁ u₂) (valAdd v₁ v₂) := by
  ipra_cases (valIsFin_or_valIsInf v₁) as [hv1_fin, hv1_inf] with [h₁, h₂]
  · ipra_cases (valIsFin_or_valIsInf v₂) as [hv2_fin, hv2_inf] with [hv1_fin, h₁, h₂]
    · have hu₁ := valIsFin_of_valLE_fin h₁ hv1_fin
      have hu₂ := valIsFin_of_valLE_fin h₂ hv2_fin
      have hs₁ := valAdd_fin_eq hu₁ hu₂
      have hs₂ := valAdd_fin_eq hv1_fin hv2_fin
      have hfin₁ := valAdd_isFin hu₁ hu₂
      have hfin₂ := valAdd_isFin hv1_fin hv2_fin
      have hle₁ : _ ⊢[PRAAx] le (valNum u₁ * valDen v₁) (valNum v₁ * valDen u₁) :=
        .orE h₁ (.botE _ (valIsFin_and_valIsInf_absurd hv1_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
      have hle₂ : _ ⊢[PRAAx] le (valNum u₂ * valDen v₂) (valNum v₂ * valDen u₂) :=
        .orE h₂ (.botE _ (valIsFin_and_valIsInf_absurd hv2_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
      have hn1 := (congrFst (congrSnd hs₁)).eqTrans (valFin_num _ _)
      have hd1 := (congrSucc (congrSnd (congrSnd hs₁))).eqTrans
        (valFin_den _ (erv_one_le_mul (valDen_pos u₁) (valDen_pos u₂)))
      have hn2 := (congrFst (congrSnd hs₂)).eqTrans (valFin_num _ _)
      have hd2 := (congrSucc (congrSnd (congrSnd hs₂))).eqTrans
        (valFin_den _ (erv_one_le_mul (valDen_pos v₁) (valDen_pos v₂)))
      have h_ineq : (valIsFin v₂ :: valIsFin v₁ :: Γ) ⊢[PRAAx]
          le ((valNum u₁ * valDen u₂ + valNum u₂ * valDen u₁) * (valDen v₁ * valDen v₂))
             ((valNum v₁ * valDen v₂ + valNum v₂ * valDen v₁) * (valDen u₁ * valDen u₂)) := by
        have p1 := mul_le_mul_right (valDen u₂ * valDen v₂) hle₁
        have p2 := mul_le_mul_right (valDen u₁ * valDen v₁) hle₂
        exact le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add p1 p2)
      exact .orI₂ (.andI hfin₁ (.andI hfin₂
        (le_congr (congrMul hn1 hd2).eqSymm (congrMul hn2 hd1).eqSymm h_ineq)))
    · exact valLE_inf_right _ (valAdd_inf_right v₁ hv2_inf)
  · exact valLE_inf_right _ (valAdd_inf_left v₂ hv1_inf)

theorem valAdd_congr {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valEq u₁ v₁) (h₂ : Γ ⊢[PRAAx] valEq u₂ v₂) :
    Γ ⊢[PRAAx] valEq (valAdd u₁ u₂) (valAdd v₁ v₂) :=
  .andI (valAdd_mono h₁.andE₁ h₂.andE₁) (valAdd_mono h₁.andE₂ h₂.andE₂)

theorem valAdd_le_left (u v : PTm n) : Γ ⊢[PRAAx] valLE u (valAdd u v) :=
  valLE_congr (valAdd_zero_right u) (valEq_refl _) (valAdd_mono (valLE_refl u) (valLE_zero_left v))

theorem valAdd_le_right (u v : PTm n) : Γ ⊢[PRAAx] valLE v (valAdd u v) :=
  valLE_congr (valAdd_zero_left v) (valEq_refl _) (valAdd_mono (valLE_zero_left u) (valLE_refl v))

theorem valAdd_lt_left {u v : PTm n} (c : PTm n)
    (hc : Γ ⊢[PRAAx] valIsFin c) (h : Γ ⊢[PRAAx] valLT u v) :
    Γ ⊢[PRAAx] valLT (valAdd u c) (valAdd v c) := by
  have hu : Γ ⊢[PRAAx] valIsFin u := valIsFin_of_valLT h
  have huc : Γ ⊢[PRAAx] valIsFin (valAdd u c) := valAdd_isFin hu hc
  refine .andI huc ?_
  ipra_cases h.andE₂ as [hv_inf, hfin] with [hu, hc]
  · exact .orI₁ (valAdd_inf_left c hv_inf)
  · ipra_obtain ⟨hv, hlt⟩ := hfin
    have hs₁ := valAdd_fin_eq hu hc
    have hs₂ := valAdd_fin_eq hv hc
    have hvc := valAdd_isFin hv hc
    have hn1 := (congrFst (congrSnd hs₁)).eqTrans (valFin_num _ _)
    have hd1 := (congrSucc (congrSnd (congrSnd hs₁))).eqTrans
      (valFin_den _ (erv_one_le_mul (valDen_pos u) (valDen_pos c)))
    have hn2 := (congrFst (congrSnd hs₂)).eqTrans (valFin_num _ _)
    have hd2 := (congrSucc (congrSnd (congrSnd hs₂))).eqTrans
      (valFin_den _ (erv_one_le_mul (valDen_pos v) (valDen_pos c)))
    have hmul := Order.mul_lt_mul_right (erv_one_le_mul (valDen_pos c) (valDen_pos c)) hlt
    have hstrict : _ ⊢[PRAAx]
        lt ((valNum u * valDen c + valNum c * valDen u) * (valDen v * valDen c))
           ((valNum v * valDen c + valNum c * valDen v) * (valDen u * valDen c)) :=
      lt_congr (by ipra_ring) (by ipra_ring)
        (erv_add_lt_le hmul (le_refl (valNum c * valDen u * valDen v * valDen c)))
    exact .orI₂ (.andI hvc (lt_congr (congrMul hn1 hd2).eqSymm (congrMul hn2 hd1).eqSymm hstrict))

theorem valAdd_lt_right (c : PTm n) {u v : PTm n}
    (hc : Γ ⊢[PRAAx] valIsFin c) (h : Γ ⊢[PRAAx] valLT u v) :
    Γ ⊢[PRAAx] valLT (valAdd c u) (valAdd c v) :=
  valLT_congr (valAdd_comm u c) (valAdd_comm v c) (valAdd_lt_left c hc h)

theorem valAdd_lt_add {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valLT u₁ v₁) (h₂ : Γ ⊢[PRAAx] valLT u₂ v₂) :
    Γ ⊢[PRAAx] valLT (valAdd u₁ u₂) (valAdd v₁ v₂) :=
  valLT_of_lt_of_le (valAdd_lt_left u₂ (valIsFin_of_valLT h₂) h₁)
    (valAdd_mono (valLE_refl v₁) (valLE_of_valLT h₂))

theorem valAdd_cancel_le_right {u v c : PTm n}
    (hc : Γ ⊢[PRAAx] valIsFin c) (h : Γ ⊢[PRAAx] valLE (valAdd u c) (valAdd v c)) :
    Γ ⊢[PRAAx] valLE u v := by
  ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hc, h]
  · have hvc_fin := valAdd_isFin hv_fin hc
    have huc_fin := valIsFin_of_valLE_fin h hvc_fin
    have hu_fin : (valIsFin v :: Γ) ⊢[PRAAx] valIsFin u := by
      ipra_cases (valIsFin_or_valIsInf u) as [huf, hui] with [huc_fin]
      · exact huf
      · exact .botE _ (valIsFin_and_valIsInf_absurd huc_fin (valAdd_inf_left c hui))
    have hs₁ := valAdd_fin_eq hu_fin hc
    have hs₂ := valAdd_fin_eq hv_fin hc
    have hle_sum : _ ⊢[PRAAx] le (valNum (valAdd u c) * valDen (valAdd v c)) (valNum (valAdd v c) * valDen (valAdd u c)) :=
      .orE h (.botE _ (valIsFin_and_valIsInf_absurd hvc_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
    have hn1 := (congrFst (congrSnd hs₁)).eqTrans (valFin_num _ _)
    have hd1 := (congrSucc (congrSnd (congrSnd hs₁))).eqTrans
      (valFin_den _ (erv_one_le_mul (valDen_pos u) (valDen_pos c)))
    have hn2 := (congrFst (congrSnd hs₂)).eqTrans (valFin_num _ _)
    have hd2 := (congrSucc (congrSnd (congrSnd hs₂))).eqTrans
      (valFin_den _ (erv_one_le_mul (valDen_pos v) (valDen_pos c)))
    have hraw := le_congr (congrMul hn1 hd2) (congrMul hn2 hd1) hle_sum
    have hshift : (valIsFin v :: Γ) ⊢[PRAAx]
        le ((valDen c * valDen c) * (valNum u * valDen v) + valNum c * valDen u * valDen v * valDen c)
           ((valDen c * valDen c) * (valNum v * valDen u) + valNum c * valDen u * valDen v * valDen c) :=
      le_congr (by ipra_ring) (by ipra_ring) hraw
    have hcc := Common.mul_cancel_le (erv_one_le_mul (valDen_pos c) (valDen_pos c))
      (le_of_add_le_add_right hshift)
    exact .orI₂ (.andI hu_fin (.andI hv_fin hcc))
  · exact .orI₁ hv_inf

theorem valAdd_cancel_eq_right {u v c : PTm n}
    (hc : Γ ⊢[PRAAx] valIsFin c) (h : Γ ⊢[PRAAx] valEq (valAdd u c) (valAdd v c)) :
    Γ ⊢[PRAAx] valEq u v :=
  .andI (valAdd_cancel_le_right hc h.andE₁) (valAdd_cancel_le_right hc h.andE₂)

theorem valNatMul_zero (v : PTm n) : Γ ⊢[PRAAx] valNatMul zero v ≐ valZero :=
  valIte_zero _ _ (.eqRefl zero)

theorem valNatMul_isFin {k v : PTm n} (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valIsFin (valNatMul k v) := by
  ipra_cases (zero_or_succ k) as [hk0, hks] with [hv]
  · have h0 := valIte_zero (valZero : PTm n)
      (valIte (fstT v) (valFin (k * valNum v) (valDen v)) valInf) hk0
    exact .impE (valIsFin_congr h0.eqSymm) valZero_isFin
  · have hk := Order.zero_lt_of_eq_succ hks
    have h1 := valIte_pos (valZero : PTm n)
      (valIte (fstT v) (valFin (k * valNum v) (valDen v)) valInf) hk
    have h2 := valIte_zero (valFin (k * valNum v) (valDen v)) valInf hv
    exact .impE (valIsFin_congr (h1.eqTrans h2).eqSymm) (valFin_isFin _ _)

theorem valNatMul_inf {k v : PTm n} (hk : Γ ⊢[PRAAx] le one k) (hv : Γ ⊢[PRAAx] valIsInf v) :
    Γ ⊢[PRAAx] valIsInf (valNatMul k v) :=
  .impE (valIsInf_congr ((valIte_pos _ _ hk).eqTrans (valIte_pos _ _ hv)).eqSymm) valInf_isInf

theorem valNatMul_valFin (k a : PTm n) {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valEq (valNatMul k (valFin a d)) (valFin (k * a) d) := by
  ipra_cases (zero_or_succ k) as [hk0, hks] with [hd]
  · have h0 := valIte_zero (valZero : PTm n)
      (valIte (fstT (valFin a d)) (valFin (k * valNum (valFin a d)) (valDen (valFin a d))) valInf) hk0
    exact valEq_trans (valEq_of_eq h0) (valEq_valFin zero one (k * a) d (le_refl one) hd (by ipra_alg with [hk0]))
  · have hk := Order.zero_lt_of_eq_succ hks
    have h1 := (valIte_pos (valZero : PTm n)
      (valIte (fstT (valFin a d)) (valFin (k * valNum (valFin a d)) (valDen (valFin a d))) valInf) hk).eqTrans
      (valIte_zero _ _ (valFin_isFin a d))
    exact valEq_of_eq (h1.eqTrans (congrPairT (.eqRefl zero) (congrPairT
      (congrMul (.eqRefl k) (valFin_num a d)) (congrPred (valFin_den a hd)))))

private theorem valNatMul_pos_fin {k v : PTm n}
    (hk : Γ ⊢[PRAAx] le one k) (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valNatMul k v ≐ valFin (k * valNum v) (valDen v) :=
  (valIte_pos _ _ hk).eqTrans (valIte_zero _ _ hv)

theorem valNatMul_one (v : PTm n) : Γ ⊢[PRAAx] valEq (valNatMul one v) v := by
  ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf]
  · have he := valNatMul_pos_fin (le_refl one) hv_fin
    exact valEq_trans (valEq_of_eq he)
      (valEq_trans (valEq_valFin (one * valNum v) (valDen v) (valNum v) (valDen v)
        (valDen_pos v) (valDen_pos v) (by ipra_ring))
        (valEq_symm (.andI
          (.orI₂ (.andI hv_fin (.andI (valFin_isFin _ _) (le_congr (.eqRefl _)
            (congrMul (valFin_num _ _) (.eqRefl _)).eqSymm (le_congr (congrMul (.eqRefl _) (valFin_den _ (valDen_pos v))).eqSymm (.eqRefl _) (le_refl _))))))
          (.orI₂ (.andI (valFin_isFin _ _) (.andI hv_fin (le_congr
            (congrMul (valFin_num _ _) (.eqRefl _)).eqSymm (congrMul (.eqRefl _) (valFin_den _ (valDen_pos v))).eqSymm (le_refl _))))))))
  · exact valEq_trans (valEq_inf_of_isInf (valNatMul_inf (le_refl one) hv_inf))
      (valEq_symm (valEq_inf_of_isInf hv_inf))

theorem valNatMul_succ (k v : PTm n) :
    Γ ⊢[PRAAx] valEq (valNatMul (succ k) v) (valAdd (valNatMul k v) v) := by
  ipra_cases (zero_or_succ k) as [hk0, hks]
  · have hlhs : _ ⊢[PRAAx] valEq (valNatMul (succ k) v) v :=
      valEq_trans (valEq_of_eq (valIte_congr (congrSucc hk0) (.eqRefl _)
        (valIte_congr (.eqRefl _) (congrPairT (.eqRefl zero) (congrPairT (congrMul (congrSucc hk0) (.eqRefl _)) (.eqRefl _))) (.eqRefl _))))
        (valNatMul_one v)
    have h0k : ((k ≐ zero) :: Γ) ⊢[PRAAx] valNatMul k v ≐ valZero :=
      valIte_zero (valZero : PTm n) (valIte (fstT v) (valFin (k * valNum v) (valDen v)) valInf) hk0
    have hrhs : _ ⊢[PRAAx] valEq (valAdd (valNatMul k v) v) v :=
      valEq_trans (valAdd_congr (valEq_of_eq h0k) (valEq_refl v)) (valAdd_zero_left v)
    exact valEq_trans hlhs (valEq_symm hrhs)
  · have hk := Order.zero_lt_of_eq_succ hks
    ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hk]
    · have hl := valNatMul_pos_fin (Common.one_le_succ k) hv_fin
      have hm := valNatMul_pos_fin hk hv_fin
      have hn : _ ⊢[PRAAx] valAdd (valNatMul k v) v ≐
          valFin ((k * valNum v) * valDen v + valNum v * valDen v) (valDen v * valDen v) :=
        (valAdd_fin_eq (valNatMul_isFin hv_fin) hv_fin).eqTrans
          (congrPairT (.eqRefl zero) (congrPairT
            (congrAdd (congrMul ((congrFst (congrSnd hm)).eqTrans (valFin_num _ _)) (.eqRefl _))
              (congrMul (.eqRefl _) ((congrSucc (congrSnd (congrSnd hm))).eqTrans (valFin_den _ (valDen_pos v)))))
            (congrPred (congrMul ((congrSucc (congrSnd (congrSnd hm))).eqTrans (valFin_den _ (valDen_pos v))) (.eqRefl _)))))
      have hcross : (valIsFin v :: (k ≐ succ (pred k)) :: Γ) ⊢[PRAAx]
          (succ k * valNum v) * (valDen v * valDen v) ≐
          ((k * valNum v) * valDen v + valNum v * valDen v) * valDen v := by
        have hs : (valIsFin v :: (k ≐ succ (pred k)) :: Γ) ⊢[PRAAx]
            succ k * valNum v ≐ k * valNum v + valNum v := succ_mul k (valNum v)
        ipra_alg with [hs]
      exact valEq_trans (valEq_of_eq hl)
        (valEq_trans (valEq_valFin _ _ _ _ (valDen_pos v) (erv_one_le_mul (valDen_pos v) (valDen_pos v)) hcross)
          (valEq_symm (valEq_of_eq hn)))
    · exact valEq_trans (valEq_inf_of_isInf (valNatMul_inf (Common.one_le_succ k) hv_inf))
        (valEq_symm (valEq_inf_of_isInf (valAdd_inf_right (valNatMul k v) hv_inf)))

theorem valNatMul_add (a b v : PTm n) :
    Γ ⊢[PRAAx] valEq (valNatMul (a + b) v) (valAdd (valNatMul a v) (valNatMul b v)) := by
  ipra_induct b using [subst_valNatMul, subst_valAdd, subst_valEq, PTm.subst_add]
  · exact valEq_trans (valEq_of_eq (valIte_congr (add_zero _) (.eqRefl _)
      (valIte_congr (.eqRefl _) (congrPairT (.eqRefl zero) (congrPairT (congrMul (add_zero _) (.eqRefl _)) (.eqRefl _))) (.eqRefl _))))
      (valEq_symm (valEq_trans (valAdd_congr (valEq_refl _) (valEq_of_eq (valNatMul_zero _))) (valAdd_zero_right _)))
  · ipra_step [ih] using [subst_valNatMul, subst_valAdd, subst_valEq, PTm.subst_add]
    ipra_scope k sh Δ shifting [a, v]
    have hl : Δ ⊢[PRAAx] valEq (valNatMul (a' + succ k) v') (valNatMul (succ (a' + k)) v') :=
      valEq_of_eq (valIte_congr (add_succ a' k) (.eqRefl _)
        (valIte_congr (.eqRefl _) (congrPairT (.eqRefl zero) (congrPairT (congrMul (add_succ a' k) (.eqRefl _)) (.eqRefl _))) (.eqRefl _)))
    have hr := valEq_trans (valNatMul_succ (a' + k) v')
      (valEq_trans (valAdd_congr ih (valEq_refl v'))
        (valEq_trans (valAdd_assoc (valNatMul a' v') (valNatMul k v') v')
          (valAdd_congr (valEq_refl _) (valEq_symm (valNatMul_succ k v')))))
    exact valEq_trans hl hr

theorem valNatMul_mul (a b v : PTm n) :
    Γ ⊢[PRAAx] valEq (valNatMul (a * b) v) (valNatMul a (valNatMul b v)) := by
  ipra_induct a using [subst_valNatMul, subst_valEq, PTm.subst_mul]
  · exact valEq_trans (valEq_of_eq ((valIte_congr (zero_mul _) (.eqRefl _)
      (valIte_congr (.eqRefl _) (congrPairT (.eqRefl zero) (congrPairT (congrMul (zero_mul _) (.eqRefl _)) (.eqRefl _))) (.eqRefl _))).eqTrans
      (valNatMul_zero _))) (valEq_symm (valEq_of_eq (valNatMul_zero _)))
  · ipra_step [ih] using [subst_valNatMul, subst_valEq, PTm.subst_mul]
    ipra_scope k sh Δ shifting [b, v]
    have hl : Δ ⊢[PRAAx] valEq (valNatMul (succ k * b') v') (valNatMul (k * b' + b') v') :=
      valEq_of_eq (valIte_congr (succ_mul k b') (.eqRefl _)
        (valIte_congr (.eqRefl _) (congrPairT (.eqRefl zero) (congrPairT (congrMul (succ_mul k b') (.eqRefl _)) (.eqRefl _))) (.eqRefl _)))
    exact valEq_trans hl
      (valEq_trans (valNatMul_add (k * b') b' v')
        (valEq_trans (valAdd_congr ih (valEq_refl _)) (valEq_symm (valNatMul_succ k (valNatMul b' v')))))

theorem valNatMul_distrib_add (k u v : PTm n) :
    Γ ⊢[PRAAx] valEq (valNatMul k (valAdd u v)) (valAdd (valNatMul k u) (valNatMul k v)) := by
  ipra_induct k using [subst_valNatMul, subst_valAdd, subst_valEq]
  · exact valEq_trans (valEq_of_eq (valNatMul_zero _))
      (valEq_symm (valEq_trans (valAdd_congr (valEq_of_eq (valNatMul_zero _)) (valEq_of_eq (valNatMul_zero _)))
        (valAdd_zero_left valZero)))
  · ipra_step [ih] using [subst_valNatMul, subst_valAdd, subst_valEq]
    ipra_scope m sh Δ shifting [u, v]
    exact valEq_trans (valNatMul_succ m (valAdd u' v'))
      (valEq_trans (valAdd_congr ih (valEq_refl _))
        (valEq_trans (valAdd_assoc (valNatMul m u') (valNatMul m v') (valAdd u' v'))
          (valEq_trans (valAdd_congr (valEq_refl _)
            (valEq_trans (valEq_symm (valAdd_assoc (valNatMul m v') u' v'))
              (valEq_trans (valAdd_congr (valAdd_comm (valNatMul m v') u') (valEq_refl v'))
                (valAdd_assoc u' (valNatMul m v') v'))))
            (valEq_trans (valEq_symm (valAdd_assoc (valNatMul m u') u' (valAdd (valNatMul m v') v')))
              (valAdd_congr (valEq_symm (valNatMul_succ m u')) (valEq_symm (valNatMul_succ m v')))))))

theorem valNatMul_mono (k : PTm n) {u v : PTm n} (h : Γ ⊢[PRAAx] valLE u v) :
    Γ ⊢[PRAAx] valLE (valNatMul k u) (valNatMul k v) := by
  ipra_cases (zero_or_succ k) as [hk0, hks] with [h]
  · have h0u : ((k ≐ zero) :: Γ) ⊢[PRAAx] valNatMul k u ≐ valZero :=
      valIte_zero (valZero : PTm n) (valIte (fstT u) (valFin (k * valNum u) (valDen u)) valInf) hk0
    exact valLE_congr (valEq_symm (valEq_of_eq h0u)) (valEq_refl _) (valLE_zero_left (valNatMul k v))
  · have hk := Order.zero_lt_of_eq_succ hks
    ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hk, h]
    · have hu := valIsFin_of_valLE_fin h hv_fin
      have hle : _ ⊢[PRAAx] le (valNum u * valDen v) (valNum v * valDen u) :=
        .orE h (.botE _ (valIsFin_and_valIsInf_absurd hv_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
      have h1 := valNatMul_pos_fin hk hu
      have h2 := valNatMul_pos_fin hk hv_fin
      exact valLE_congr (valEq_symm (valEq_of_eq h1)) (valEq_symm (valEq_of_eq h2))
        (valLE_valFin _ _ _ _ (valDen_pos u) (valDen_pos v)
          (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left k hle)))
    · exact valLE_inf_right _ (valNatMul_inf hk hv_inf)

theorem valNatMul_congr (k : PTm n) {u v : PTm n} (h : Γ ⊢[PRAAx] valEq u v) :
    Γ ⊢[PRAAx] valEq (valNatMul k u) (valNatMul k v) :=
  .andI (valNatMul_mono k h.andE₁) (valNatMul_mono k h.andE₂)

theorem valNatMul_congr_full {k k' u v : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ k') (hv : Γ ⊢[PRAAx] valEq u v) :
    Γ ⊢[PRAAx] valEq (valNatMul k u) (valNatMul k' v) := by
  have hkk : Γ ⊢[PRAAx] valNatMul k u ≐ valNatMul k' u := by
    ipra_congr (valNatMul (var 0) (var 1) : PTm 2) with [hk, .eqRefl u]
  exact valEq_trans (valEq_of_eq hkk) (valNatMul_congr k' hv)

theorem valNatMul_cancel_le {k u v : PTm n}
    (hk : Γ ⊢[PRAAx] le one k) (h : Γ ⊢[PRAAx] valLE (valNatMul k u) (valNatMul k v)) :
    Γ ⊢[PRAAx] valLE u v := by
  ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hk, h]
  · have hkv_fin := valNatMul_isFin (k := k) hv_fin
    have hku_fin := valIsFin_of_valLE_fin h hkv_fin
    have hu_fin : (valIsFin v :: Γ) ⊢[PRAAx] valIsFin u := by
      ipra_cases (valIsFin_or_valIsInf u) as [huf, hui] with [hku_fin, hk]
      · exact huf
      · exact .botE _ (valIsFin_and_valIsInf_absurd hku_fin (valNatMul_inf hk hui))
    have h1 := valNatMul_pos_fin hk hu_fin
    have h2 := valNatMul_pos_fin hk hv_fin
    have hle := valLE_valFin_elim (valDen_pos u) (valDen_pos v)
      (valLE_congr (valEq_of_eq h1) (valEq_of_eq h2) h)
    have hmul : _ ⊢[PRAAx] le (k * (valNum u * valDen v)) (k * (valNum v * valDen u)) :=
      le_congr (by ipra_ring) (by ipra_ring) hle
    exact .orI₂ (.andI hu_fin (.andI hv_fin (Common.mul_cancel_le hk hmul)))
  · exact .orI₁ hv_inf

theorem valNatMul_le_of_le_nat {a b : PTm n} (v : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] valLE (valNatMul a v) (valNatMul b v) := by
  ipra_cases (zero_or_succ a) as [ha0, has] with [h]
  · have h0 : ((a ≐ zero) :: Γ) ⊢[PRAAx] valNatMul a v ≐ valZero :=
      valIte_zero (valZero : PTm n) (valIte (fstT v) (valFin (a * valNum v) (valDen v)) valInf) ha0
    exact valLE_congr (valEq_symm (valEq_of_eq h0)) (valEq_refl _) (valLE_zero_left _)
  · have ha := Order.zero_lt_of_eq_succ has
    have hb := le_trans ha h
    ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [ha, hb, h]
    · have h1 := valNatMul_pos_fin ha hv_fin
      have h2 := valNatMul_pos_fin hb hv_fin
      exact valLE_congr (valEq_symm (valEq_of_eq h1)) (valEq_symm (valEq_of_eq h2))
        (valLE_valFin _ _ _ _ (valDen_pos v) (valDen_pos v)
          (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (valNum v * valDen v) h)))
    · exact valLE_inf_right _ (valNatMul_inf hb hv_inf)

private theorem valMul_fin_eq {u v : PTm n}
    (hu : Γ ⊢[PRAAx] valIsFin u) (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valMul u v ≐ valFin (valNum u * valNum v) (valDen u * valDen v) :=
  valIte_zero _ _ ((congrAdd hu hv).eqTrans (add_zero zero))

theorem valMul_isFin {u v : PTm n}
    (hu : Γ ⊢[PRAAx] valIsFin u) (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valIsFin (valMul u v) :=
  .impE (valIsFin_congr (valMul_fin_eq hu hv).eqSymm) (valFin_isFin _ _)

theorem valMul_inf_left {u : PTm n} (v : PTm n) (hu : Γ ⊢[PRAAx] valIsInf u) :
    Γ ⊢[PRAAx] valIsInf (valMul u v) :=
  .impE (valIsInf_congr (valIte_pos _ _ (le_trans hu (le_add_right (fstT u) (fstT v)))).eqSymm)
    valInf_isInf

theorem valMul_inf_right (u : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] valIsInf v) :
    Γ ⊢[PRAAx] valIsInf (valMul u v) :=
  .impE (valIsInf_congr (valIte_pos _ _ (le_trans hv (le_add_left (fstT v) (fstT u)))).eqSymm)
    valInf_isInf

theorem valMul_valFin (a₁ d₁ a₂ d₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one d₁) (hd₂ : Γ ⊢[PRAAx] le one d₂) :
    Γ ⊢[PRAAx] valEq (valMul (valFin a₁ d₁) (valFin a₂ d₂)) (valFin (a₁ * a₂) (d₁ * d₂)) :=
  valEq_of_eq ((valMul_fin_eq (valFin_isFin a₁ d₁) (valFin_isFin a₂ d₂)).eqTrans
    (congrPairT (.eqRefl zero) (congrPairT (congrMul (valFin_num a₁ d₁) (valFin_num a₂ d₂))
      (congrPred (congrMul (valFin_den a₁ hd₁) (valFin_den a₂ hd₂))))))

theorem valMul_comm (u v : PTm n) : Γ ⊢[PRAAx] valEq (valMul u v) (valMul v u) := by
  ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf]
  · ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hu_fin]
    · exact valEq_trans (valEq_of_eq (valMul_fin_eq hu_fin hv_fin))
        (valEq_trans (valEq_of_eq (congrPairT (.eqRefl zero) (congrPairT (mul_comm _ _) (congrPred (mul_comm _ _)))))
          (valEq_symm (valEq_of_eq (valMul_fin_eq hv_fin hu_fin))))
    · exact .andI (valLE_inf_right _ (valMul_inf_left u hv_inf))
        (valLE_inf_right _ (valMul_inf_right u hv_inf))
  · exact .andI (valLE_inf_right _ (valMul_inf_right v hu_inf))
      (valLE_inf_right _ (valMul_inf_left v hu_inf))

theorem valMul_one_left (v : PTm n) : Γ ⊢[PRAAx] valEq (valMul valOne v) v := by
  ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf]
  · have hm := valMul_fin_eq valOne_isFin hv_fin
    have hd : (valIsFin v :: Γ) ⊢[PRAAx] le one (valDen (valOne : PTm n) * valDen v) :=
      erv_one_le_mul (valDen_pos valOne) (valDen_pos v)
    have hnum := (valFin_num (Γ := (valIsFin v :: Γ)) (valNum (valOne : PTm n) * valNum v) (valDen (valOne : PTm n) * valDen v)).eqTrans
      ((congrMul valOne_num (.eqRefl _)).eqTrans (one_mul _))
    have hden := (valFin_den (valNum (valOne : PTm n) * valNum v) hd).eqTrans
      ((congrMul valOne_den (.eqRefl _)).eqTrans (one_mul _))
    exact valEq_trans (valEq_of_eq hm) (.andI
      (.orI₂ (.andI (valFin_isFin _ _) (.andI hv_fin
        (le_congr (congrMul hnum (.eqRefl _)).eqSymm (congrMul (.eqRefl _) hden).eqSymm (le_refl _)))))
      (.orI₂ (.andI hv_fin (.andI (valFin_isFin _ _)
        (le_congr (congrMul (.eqRefl _) hden).eqSymm (congrMul hnum (.eqRefl _)).eqSymm (le_refl _))))))
  · exact valEq_trans (valEq_inf_of_isInf (valMul_inf_right valOne hv_inf))
      (valEq_symm (valEq_inf_of_isInf hv_inf))

theorem valMul_one_right (v : PTm n) : Γ ⊢[PRAAx] valEq (valMul v valOne) v :=
  valEq_trans (valMul_comm v valOne) (valMul_one_left v)

theorem valMul_zero_left {v : PTm n} (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valEq (valMul valZero v) valZero := by
  have hm := valMul_fin_eq valZero_isFin hv
  have hd : Γ ⊢[PRAAx] le one (valDen (valZero : PTm n) * valDen v) :=
    erv_one_le_mul (valDen_pos valZero) (valDen_pos v)
  have hzero : Γ ⊢[PRAAx] (valNum (valZero : PTm n) * valNum v) * one ≐ zero * (valDen (valZero : PTm n) * valDen v) := by
    have hnz : Γ ⊢[PRAAx] valNum (valZero : PTm n) ≐ zero := valZero_num
    ipra_alg with [hnz]
  exact valEq_trans (valEq_of_eq hm) (valEq_valFin _ _ zero one hd (le_refl one) hzero)

theorem valMul_assoc (u v w : PTm n) :
    Γ ⊢[PRAAx] valEq (valMul (valMul u v) w) (valMul u (valMul v w)) := by
  ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf]
  · ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hu_fin]
    · ipra_cases (valIsFin_or_valIsInf w) as [hw_fin, hw_inf] with [hu_fin, hv_fin]
      · have huv_fin := valMul_fin_eq hu_fin hv_fin
        have hvw_fin := valMul_fin_eq hv_fin hw_fin
        have hduv : (valIsFin w :: valIsFin v :: valIsFin u :: Γ) ⊢[PRAAx]
            le one ((valDen u * valDen v) * valDen w) :=
          erv_one_le_mul (erv_one_le_mul (valDen_pos u) (valDen_pos v)) (valDen_pos w)
        have hdvw : (valIsFin w :: valIsFin v :: valIsFin u :: Γ) ⊢[PRAAx]
            le one (valDen u * (valDen v * valDen w)) :=
          erv_one_le_mul (valDen_pos u) (erv_one_le_mul (valDen_pos v) (valDen_pos w))
        have hnuv := (congrFst (congrSnd huv_fin)).eqTrans (valFin_num _ _)
        have hduv_d := (congrSucc (congrSnd (congrSnd huv_fin))).eqTrans
          (valFin_den _ (erv_one_le_mul (valDen_pos u) (valDen_pos v)))
        have hnvw := (congrFst (congrSnd hvw_fin)).eqTrans (valFin_num _ _)
        have hdvw_d := (congrSucc (congrSnd (congrSnd hvw_fin))).eqTrans
          (valFin_den _ (erv_one_le_mul (valDen_pos v) (valDen_pos w)))
        have h1eq : _ ⊢[PRAAx] valMul (valMul u v) w ≐
            valFin ((valNum u * valNum v) * valNum w) ((valDen u * valDen v) * valDen w) :=
          (valMul_fin_eq (valMul_isFin hu_fin hv_fin) hw_fin).eqTrans
            (congrPairT (.eqRefl zero) (congrPairT (congrMul hnuv (.eqRefl _))
              (congrPred (congrMul hduv_d (.eqRefl _)))))
        have h2eq : _ ⊢[PRAAx] valMul u (valMul v w) ≐
            valFin (valNum u * (valNum v * valNum w)) (valDen u * (valDen v * valDen w)) :=
          (valMul_fin_eq hu_fin (valMul_isFin hv_fin hw_fin)).eqTrans
            (congrPairT (.eqRefl zero) (congrPairT (congrMul (.eqRefl _) hnvw)
              (congrPred (congrMul (.eqRefl _) hdvw_d))))
        exact valEq_trans (valEq_of_eq h1eq)
          (valEq_trans (valEq_valFin _ _ _ _ hduv hdvw (by ipra_ring)) (valEq_symm (valEq_of_eq h2eq)))
      · exact .andI (valLE_inf_right _ (valMul_inf_right u (valMul_inf_right v hw_inf)))
          (valLE_inf_right _ (valMul_inf_right (valMul u v) hw_inf))
    · exact .andI (valLE_inf_right _ (valMul_inf_right u (valMul_inf_left w hv_inf)))
        (valLE_inf_right _ (valMul_inf_left w (valMul_inf_right u hv_inf)))
  · exact .andI (valLE_inf_right _ (valMul_inf_left (valMul v w) hu_inf))
      (valLE_inf_right _ (valMul_inf_left w (valMul_inf_left v hu_inf)))

theorem valMul_mono {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valLE u₁ v₁) (h₂ : Γ ⊢[PRAAx] valLE u₂ v₂) :
    Γ ⊢[PRAAx] valLE (valMul u₁ u₂) (valMul v₁ v₂) := by
  ipra_cases (valIsFin_or_valIsInf v₁) as [hv1_fin, hv1_inf] with [h₁, h₂]
  · ipra_cases (valIsFin_or_valIsInf v₂) as [hv2_fin, hv2_inf] with [hv1_fin, h₁, h₂]
    · have hu₁ := valIsFin_of_valLE_fin h₁ hv1_fin
      have hu₂ := valIsFin_of_valLE_fin h₂ hv2_fin
      have hle₁ : _ ⊢[PRAAx] le (valNum u₁ * valDen v₁) (valNum v₁ * valDen u₁) :=
        .orE h₁ (.botE _ (valIsFin_and_valIsInf_absurd hv1_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
      have hle₂ : _ ⊢[PRAAx] le (valNum u₂ * valDen v₂) (valNum v₂ * valDen u₂) :=
        .orE h₂ (.botE _ (valIsFin_and_valIsInf_absurd hv2_fin.wk Prf.hyp0)) Prf.hyp0.andE₂.andE₂
      have hs₁ := valMul_fin_eq hu₁ hu₂
      have hs₂ := valMul_fin_eq hv1_fin hv2_fin
      have hn1 := (congrFst (congrSnd hs₁)).eqTrans (valFin_num _ _)
      have hd1 := (congrSucc (congrSnd (congrSnd hs₁))).eqTrans
        (valFin_den _ (erv_one_le_mul (valDen_pos u₁) (valDen_pos u₂)))
      have hn2 := (congrFst (congrSnd hs₂)).eqTrans (valFin_num _ _)
      have hd2 := (congrSucc (congrSnd (congrSnd hs₂))).eqTrans
        (valFin_den _ (erv_one_le_mul (valDen_pos v₁) (valDen_pos v₂)))
      have h_ineq : _ ⊢[PRAAx] le ((valNum u₁ * valNum u₂) * (valDen v₁ * valDen v₂))
          ((valNum v₁ * valNum v₂) * (valDen u₁ * valDen u₂)) :=
        le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul hle₁ hle₂)
      exact .orI₂ (.andI (valMul_isFin hu₁ hu₂) (.andI (valMul_isFin hv1_fin hv2_fin)
        (le_congr (congrMul hn1 hd2).eqSymm (congrMul hn2 hd1).eqSymm h_ineq)))
    · exact valLE_inf_right _ (valMul_inf_right v₁ hv2_inf)
  · exact valLE_inf_right _ (valMul_inf_left v₂ hv1_inf)

theorem valMul_congr {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valEq u₁ v₁) (h₂ : Γ ⊢[PRAAx] valEq u₂ v₂) :
    Γ ⊢[PRAAx] valEq (valMul u₁ u₂) (valMul v₁ v₂) :=
  .andI (valMul_mono h₁.andE₁ h₂.andE₁) (valMul_mono h₁.andE₂ h₂.andE₂)

theorem valMul_add_left (c u v : PTm n) :
    Γ ⊢[PRAAx] valEq (valMul c (valAdd u v)) (valAdd (valMul c u) (valMul c v)) := by
  ipra_cases (valIsFin_or_valIsInf c) as [hc_fin, hc_inf]
  · ipra_cases (valIsFin_or_valIsInf u) as [hu_fin, hu_inf] with [hc_fin]
    · ipra_cases (valIsFin_or_valIsInf v) as [hv_fin, hv_inf] with [hc_fin, hu_fin]
      · have huv := valAdd_fin_eq hu_fin hv_fin
        have hcu := valMul_fin_eq hc_fin hu_fin
        have hcv := valMul_fin_eq hc_fin hv_fin
        have hduv : (valIsFin v :: valIsFin u :: valIsFin c :: Γ) ⊢[PRAAx] le one (valDen u * valDen v) :=
          erv_one_le_mul (valDen_pos u) (valDen_pos v)
        have hdcu : (valIsFin v :: valIsFin u :: valIsFin c :: Γ) ⊢[PRAAx] le one (valDen c * valDen u) :=
          erv_one_le_mul (valDen_pos c) (valDen_pos u)
        have hdcv : (valIsFin v :: valIsFin u :: valIsFin c :: Γ) ⊢[PRAAx] le one (valDen c * valDen v) :=
          erv_one_le_mul (valDen_pos c) (valDen_pos v)
        have h1eq : _ ⊢[PRAAx] valMul c (valAdd u v) ≐
            valFin (valNum c * (valNum u * valDen v + valNum v * valDen u))
              (valDen c * (valDen u * valDen v)) :=
          (valMul_fin_eq hc_fin (valAdd_isFin hu_fin hv_fin)).eqTrans
            (congrPairT (.eqRefl zero) (congrPairT
              (congrMul (.eqRefl _) ((congrFst (congrSnd huv)).eqTrans (valFin_num _ _)))
              (congrPred (congrMul (.eqRefl _) ((congrSucc (congrSnd (congrSnd huv))).eqTrans (valFin_den _ hduv))))))
        have h2eq : _ ⊢[PRAAx] valAdd (valMul c u) (valMul c v) ≐
            valFin ((valNum c * valNum u) * (valDen c * valDen v) +
              (valNum c * valNum v) * (valDen c * valDen u))
              ((valDen c * valDen u) * (valDen c * valDen v)) :=
          (valAdd_fin_eq (valMul_isFin hc_fin hu_fin) (valMul_isFin hc_fin hv_fin)).eqTrans
            (congrPairT (.eqRefl zero) (congrPairT
              (congrAdd (congrMul ((congrFst (congrSnd hcu)).eqTrans (valFin_num _ _))
                  ((congrSucc (congrSnd (congrSnd hcv))).eqTrans (valFin_den _ hdcv)))
                (congrMul ((congrFst (congrSnd hcv)).eqTrans (valFin_num _ _))
                  ((congrSucc (congrSnd (congrSnd hcu))).eqTrans (valFin_den _ hdcu))))
              (congrPred (congrMul ((congrSucc (congrSnd (congrSnd hcu))).eqTrans (valFin_den _ hdcu))
                ((congrSucc (congrSnd (congrSnd hcv))).eqTrans (valFin_den _ hdcv))))))
        exact valEq_trans (valEq_of_eq h1eq)
          (valEq_trans (valEq_valFin _ _ _ _ (erv_one_le_mul (valDen_pos c) hduv)
            (erv_one_le_mul hdcu hdcv) (by ipra_ring)) (valEq_symm (valEq_of_eq h2eq)))
      · exact .andI (valLE_inf_right _ (valAdd_inf_right (valMul c u) (valMul_inf_right c hv_inf)))
          (valLE_inf_right _ (valMul_inf_right c (valAdd_inf_right u hv_inf)))
    · exact .andI (valLE_inf_right _ (valAdd_inf_left (valMul c v) (valMul_inf_right c hu_inf)))
        (valLE_inf_right _ (valMul_inf_right c (valAdd_inf_left v hu_inf)))
  · exact .andI (valLE_inf_right _ (valAdd_inf_left (valMul c v) (valMul_inf_left u hc_inf)))
      (valLE_inf_right _ (valMul_inf_left (valAdd u v) hc_inf))

theorem valMul_lt_left {c u v : PTm n}
    (hc : Γ ⊢[PRAAx] valIsFin c) (hc_pos : Γ ⊢[PRAAx] le one (valNum c))
    (h : Γ ⊢[PRAAx] valLT u v) :
    Γ ⊢[PRAAx] valLT (valMul c u) (valMul c v) := by
  have hu : Γ ⊢[PRAAx] valIsFin u := valIsFin_of_valLT h
  refine .andI (valMul_isFin hc hu) ?_
  ipra_cases h.andE₂ as [hv_inf, hfin] with [hc, hc_pos, hu]
  · exact .orI₁ (valMul_inf_right c hv_inf)
  · ipra_obtain ⟨hv, hlt⟩ := hfin
    have hcu := valMul_fin_eq hc hu
    have hcv := valMul_fin_eq hc hv
    have hn1 := (congrFst (congrSnd hcu)).eqTrans (valFin_num _ _)
    have hd1 := (congrSucc (congrSnd (congrSnd hcu))).eqTrans
      (valFin_den _ (erv_one_le_mul (valDen_pos c) (valDen_pos u)))
    have hn2 := (congrFst (congrSnd hcv)).eqTrans (valFin_num _ _)
    have hd2 := (congrSucc (congrSnd (congrSnd hcv))).eqTrans
      (valFin_den _ (erv_one_le_mul (valDen_pos c) (valDen_pos v)))
    have hpos := erv_one_le_mul hc_pos (valDen_pos c)
    have hmul : ((valIsFin v ⋏ lt (valNum u * valDen v) (valNum v * valDen u)) :: Γ) ⊢[PRAAx]
        lt ((valNum c * valNum u) * (valDen c * valDen v))
           ((valNum c * valNum v) * (valDen c * valDen u)) :=
      lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_left hpos hlt)
    exact .orI₂ (.andI (valMul_isFin hc hv) (lt_congr (congrMul hn1 hd2).eqSymm (congrMul hn2 hd1).eqSymm hmul))

theorem valMul_natMul (k : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valEq (valMul (valFin k one) v) (valNatMul k v) := by
  ipra_cases (zero_or_succ k) as [hk0, hks] with [hv]
  · have hfin0 : ((k ≐ zero) :: Γ) ⊢[PRAAx] valFin k one ≐ valZero :=
      congrPairT (.eqRefl zero) (congrPairT hk0 (.eqRefl (pred one)))
    have hmul : ((k ≐ zero) :: Γ) ⊢[PRAAx] valMul (valFin k one) v ≐ valMul valZero v := by
      ipra_congr (valMul (var 0) (var 1) : PTm 2) with [hfin0, .eqRefl v]
    have hnat : ((k ≐ zero) :: Γ) ⊢[PRAAx] valNatMul k v ≐ valZero :=
      valIte_zero (valZero : PTm n) (valIte (fstT v) (valFin (k * valNum v) (valDen v)) valInf) hk0
    exact valEq_trans (valEq_of_eq hmul) (valEq_trans (valMul_zero_left hv) (valEq_symm (valEq_of_eq hnat)))
  · have hk := Order.zero_lt_of_eq_succ hks
    have hl := (valMul_fin_eq (valFin_isFin k one) hv).eqTrans
      (congrPairT (.eqRefl zero) (congrPairT (congrMul (valFin_num k one) (.eqRefl _))
        (congrPred (congrMul (valFin_den k (le_refl one)) (.eqRefl _)))))
    have hr := valNatMul_pos_fin hk hv
    exact valEq_trans (valEq_of_eq hl)
      (valEq_trans (valEq_valFin _ _ _ _ (erv_one_le_mul (le_refl one) (valDen_pos v)) (valDen_pos v) (by ipra_ring))
        (valEq_symm (valEq_of_eq hr)))

theorem valMin_eq_left {u v : PTm n} (h : Γ ⊢[PRAAx] valLE u v) :
    Γ ⊢[PRAAx] valMin u v ≐ u :=
  valIte_zero u v (valLEBool_zero_of_le h)

theorem valMin_eq_right {u v : PTm n} (h : Γ ⊢[PRAAx] valLT v u) :
    Γ ⊢[PRAAx] valMin u v ≐ v :=
  valIte_pos u v (le_congr (.eqRefl one) (valLEBool_one_of_lt h).eqSymm (le_refl one))

theorem valMin_valEq_right {u v : PTm n} (h : Γ ⊢[PRAAx] valLE v u) :
    Γ ⊢[PRAAx] valEq (valMin u v) v :=
  .orE (valLE_or_valLT u v)
    (valEq_trans (valEq_of_eq (valMin_eq_left Prf.hyp0)) (.andI Prf.hyp0 h.wk))
    (valEq_of_eq (valMin_eq_right Prf.hyp0))

theorem valMin_le_left (u v : PTm n) : Γ ⊢[PRAAx] valLE (valMin u v) u :=
  .orE (valLE_or_valLT u v)
    (valLE_congr (valEq_symm (valEq_of_eq (valMin_eq_left Prf.hyp0))) (valEq_refl u) (valLE_refl u))
    (valLE_congr (valEq_symm (valEq_of_eq (valMin_eq_right Prf.hyp0))) (valEq_refl u) (valLE_of_valLT Prf.hyp0))

theorem valMin_le_right (u v : PTm n) : Γ ⊢[PRAAx] valLE (valMin u v) v :=
  .orE (valLE_or_valLT u v)
    (valLE_congr (valEq_symm (valEq_of_eq (valMin_eq_left Prf.hyp0))) (valEq_refl v) Prf.hyp0)
    (valLE_congr (valEq_symm (valEq_of_eq (valMin_eq_right Prf.hyp0))) (valEq_refl v) (valLE_refl v))

theorem valLE_min {w u v : PTm n}
    (hu : Γ ⊢[PRAAx] valLE w u) (hv : Γ ⊢[PRAAx] valLE w v) :
    Γ ⊢[PRAAx] valLE w (valMin u v) :=
  .orE (valLE_or_valLT u v)
    (valLE_congr (valEq_refl w) (valEq_symm (valEq_of_eq (valMin_eq_left Prf.hyp0))) hu.wk)
    (valLE_congr (valEq_refl w) (valEq_symm (valEq_of_eq (valMin_eq_right Prf.hyp0))) hv.wk)

theorem valMin_comm (u v : PTm n) : Γ ⊢[PRAAx] valEq (valMin u v) (valMin v u) :=
  .andI (valLE_min (valMin_le_right u v) (valMin_le_left u v))
    (valLE_min (valMin_le_right v u) (valMin_le_left v u))

theorem valMin_assoc (u v w : PTm n) :
    Γ ⊢[PRAAx] valEq (valMin (valMin u v) w) (valMin u (valMin v w)) :=
  .andI
    (valLE_min (valLE_trans (valMin_le_left _ w) (valMin_le_left u v))
      (valLE_min (valLE_trans (valMin_le_left _ w) (valMin_le_right u v)) (valMin_le_right _ w)))
    (valLE_min (valLE_min (valMin_le_left u _) (valLE_trans (valMin_le_right u _) (valMin_le_left v w)))
      (valLE_trans (valMin_le_right u _) (valMin_le_right v w)))

theorem valMin_mono {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valLE u₁ v₁) (h₂ : Γ ⊢[PRAAx] valLE u₂ v₂) :
    Γ ⊢[PRAAx] valLE (valMin u₁ u₂) (valMin v₁ v₂) :=
  valLE_min (valLE_trans (valMin_le_left u₁ u₂) h₁) (valLE_trans (valMin_le_right u₁ u₂) h₂)

theorem valMin_congr {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valEq u₁ v₁) (h₂ : Γ ⊢[PRAAx] valEq u₂ v₂) :
    Γ ⊢[PRAAx] valEq (valMin u₁ u₂) (valMin v₁ v₂) :=
  .andI (valMin_mono h₁.andE₁ h₂.andE₁) (valMin_mono h₁.andE₂ h₂.andE₂)

theorem valMin_isFin_left {u : PTm n} (v : PTm n) (hu : Γ ⊢[PRAAx] valIsFin u) :
    Γ ⊢[PRAAx] valIsFin (valMin u v) :=
  valIsFin_of_valLE_fin (valMin_le_left u v) hu

theorem valMin_isFin_right (u : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] valIsFin v) :
    Γ ⊢[PRAAx] valIsFin (valMin u v) :=
  valIsFin_of_valLE_fin (valMin_le_right u v) hv

theorem valMin_inf_right (u : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] valIsInf v) :
    Γ ⊢[PRAAx] valMin u v ≐ u :=
  valMin_eq_left (valLE_inf_right u hv)

theorem valMin_add_left (a u v : PTm n) :
    Γ ⊢[PRAAx] valEq (valAdd a (valMin u v)) (valMin (valAdd a u) (valAdd a v)) :=
  .orE (valLE_or_valLT u v)
    (valEq_trans (valAdd_congr (valEq_refl a) (valEq_of_eq (valMin_eq_left Prf.hyp0)))
      (valEq_symm (valEq_of_eq (valMin_eq_left (valAdd_mono (valLE_refl a) Prf.hyp0)))))
    (valEq_trans (valAdd_congr (valEq_refl a) (valEq_of_eq (valMin_eq_right Prf.hyp0)))
      (valEq_symm (valMin_valEq_right (valAdd_mono (valLE_refl a) (valLE_of_valLT Prf.hyp0)))))

theorem valMin_add_right (u v a : PTm n) :
    Γ ⊢[PRAAx] valEq (valAdd (valMin u v) a) (valMin (valAdd u a) (valAdd v a)) :=
  valEq_trans (valAdd_comm (valMin u v) a)
    (valEq_trans (valMin_add_left a u v)
      (valMin_congr (valAdd_comm a u) (valAdd_comm a v)))

theorem valMin_eq_of_lt {u v δ : PTm n}
    (hle : Γ ⊢[PRAAx] valLE (valMin u v) δ) (hlt : Γ ⊢[PRAAx] valLT δ v) :
    Γ ⊢[PRAAx] valMin u v ≐ u :=
  .orE (valLE_or_valLT u v) (valMin_eq_left Prf.hyp0)
    (.botE _ (valLE_and_valLT_absurd (valLE_congr (valEq_of_eq (valMin_eq_right Prf.hyp0)) (valEq_refl δ) hle.wk) hlt.wk))

theorem valMax_eq_right {u v : PTm n} (h : Γ ⊢[PRAAx] valLE u v) :
    Γ ⊢[PRAAx] valMax u v ≐ v :=
  valIte_zero v u (valLEBool_zero_of_le h)

theorem valMax_eq_left {u v : PTm n} (h : Γ ⊢[PRAAx] valLT v u) :
    Γ ⊢[PRAAx] valMax u v ≐ u :=
  valIte_pos v u (le_congr (.eqRefl one) (valLEBool_one_of_lt h).eqSymm (le_refl one))

theorem valMax_ge_left (u v : PTm n) : Γ ⊢[PRAAx] valLE u (valMax u v) :=
  .orE (valLE_or_valLT u v)
    (valLE_congr (valEq_refl u) (valEq_symm (valEq_of_eq (valMax_eq_right Prf.hyp0))) Prf.hyp0)
    (valLE_congr (valEq_refl u) (valEq_symm (valEq_of_eq (valMax_eq_left Prf.hyp0))) (valLE_refl u))

theorem valMax_ge_right (u v : PTm n) : Γ ⊢[PRAAx] valLE v (valMax u v) :=
  .orE (valLE_or_valLT u v)
    (valLE_congr (valEq_refl v) (valEq_symm (valEq_of_eq (valMax_eq_right Prf.hyp0))) (valLE_refl v))
    (valLE_congr (valEq_refl v) (valEq_symm (valEq_of_eq (valMax_eq_left Prf.hyp0))) (valLE_of_valLT Prf.hyp0))

theorem valMax_le {u v w : PTm n}
    (hu : Γ ⊢[PRAAx] valLE u w) (hv : Γ ⊢[PRAAx] valLE v w) :
    Γ ⊢[PRAAx] valLE (valMax u v) w :=
  .orE (valLE_or_valLT u v)
    (valLE_congr (valEq_symm (valEq_of_eq (valMax_eq_right Prf.hyp0))) (valEq_refl w) hv.wk)
    (valLE_congr (valEq_symm (valEq_of_eq (valMax_eq_left Prf.hyp0))) (valEq_refl w) hu.wk)

theorem valMax_comm (u v : PTm n) : Γ ⊢[PRAAx] valEq (valMax u v) (valMax v u) :=
  .andI (valMax_le (valMax_ge_right v u) (valMax_ge_left v u))
    (valMax_le (valMax_ge_right u v) (valMax_ge_left u v))

theorem valMax_mono {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valLE u₁ v₁) (h₂ : Γ ⊢[PRAAx] valLE u₂ v₂) :
    Γ ⊢[PRAAx] valLE (valMax u₁ u₂) (valMax v₁ v₂) :=
  valMax_le (valLE_trans h₁ (valMax_ge_left v₁ v₂)) (valLE_trans h₂ (valMax_ge_right v₁ v₂))

theorem valMax_congr {u₁ v₁ u₂ v₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] valEq u₁ v₁) (h₂ : Γ ⊢[PRAAx] valEq u₂ v₂) :
    Γ ⊢[PRAAx] valEq (valMax u₁ u₂) (valMax v₁ v₂) :=
  .andI (valMax_mono h₁.andE₁ h₂.andE₁) (valMax_mono h₁.andE₂ h₂.andE₂)

/-! ## Section 3: Finite Valuation Sums, Splitting & Fubini Swap -/

private def valSumStep (f : PTm 2) : PTm 3 :=
  valAdd (var 1) (inst2 f (var 0) (var 2))

/-- Bounded sum `∑_{i < m} f(i, x)` over extended valuations `ℚ≥0 ∪ {∞}`. -/
def valSum (f : PTm 2) (m x : PTm n) : PTm n :=
  ap2 (rec2 valZero (valSumStep f)) m x

ipra_subst valSum

theorem valSum_zero (f : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] valSum f zero x ≐ valZero := by
  simpa [valSum] using rec2_zero (Γ := Γ) valZero (valSumStep f) x

theorem valSum_succ (f : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] valSum f (succ m) x ≐ valAdd (valSum f m x) (inst2 f m x) := by
  have h := rec2_succ (Γ := Γ) valZero (valSumStep f) m x
  simp only [valSumStep, subst_valAdd, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  exact h

theorem valSum_congr (f g : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] valEq (valSum f m x) (valSum g m y) := by
  ipra_induct_upto m using [subst_valSum, subst_valEq]
  · exact valEq_trans (valEq_of_eq (valSum_zero f x)) (valEq_symm (valEq_of_eq (valSum_zero g y)))
  · ipra_step [ih, hi] using [subst_valSum, subst_valEq]
    ipra_scope k sh Δ shifting [x, y]
    exact valEq_trans (valEq_of_eq (valSum_succ f k x'))
      (valEq_trans (valAdd_congr ih (h.allOpen.wk2.impE hi)) (valEq_symm (valEq_of_eq (valSum_succ g k y'))))

theorem valSum_mono (f g : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] valLE (valSum f m x) (valSum g m y) := by
  ipra_induct_upto m using [subst_valSum, subst_valLE]
  · exact valLE_congr (valEq_symm (valEq_of_eq (valSum_zero f x))) (valEq_symm (valEq_of_eq (valSum_zero g y)))
      (valLE_refl valZero)
  · ipra_step [ih, hi] using [subst_valSum, subst_valLE]
    ipra_scope k sh Δ shifting [x, y]
    exact valLE_congr (valEq_symm (valEq_of_eq (valSum_succ f k x')))
      (valEq_symm (valEq_of_eq (valSum_succ g k y')))
      (valAdd_mono ih (h.allOpen.wk2.impE hi))

private theorem valSum_lt_of_lt_succ (f g : PTm 2) (k x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift k)) ⟶
      valLT (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] valLT (valSum f (succ k) x) (valSum g (succ k) y) := by
  ipra_induct_upto k using [subst_valSum, subst_valLT, PTm.subst_succ]
  · have hlt0 : Γ ⊢[PRAAx] valLT (inst2 f zero x) (inst2 g zero y) := by
      ipra_elim h at zero with [Order.lt_succ_of_le (zero_le k)] using
        [subst_lt, PTm.subst_succ, subst_valLT, subst_inst2]
    have hl : Γ ⊢[PRAAx] valEq (valSum f (succ zero) x) (inst2 f zero x) :=
      valEq_trans (valEq_of_eq (valSum_succ f zero x))
        (valEq_trans (valAdd_congr (valEq_of_eq (valSum_zero f x)) (valEq_refl _)) (valAdd_zero_left _))
    have hr : Γ ⊢[PRAAx] valEq (valSum g (succ zero) y) (inst2 g zero y) :=
      valEq_trans (valEq_of_eq (valSum_succ g zero y))
        (valEq_trans (valAdd_congr (valEq_of_eq (valSum_zero g y)) (valEq_refl _)) (valAdd_zero_left _))
    exact valLT_congr (valEq_symm hl) (valEq_symm hr) hlt0
  · ipra_step [ih, hi] with [h] using [subst_valSum, subst_valLT, PTm.subst_succ]
    ipra_scope t sh Δ shifting [x, y]
    have hlt_k : Δ ⊢[PRAAx] lt (succ t) (succ (sh k)) := Order.succ_le_succ hi
    have hlt_t : Δ ⊢[PRAAx] valLT (inst2 f (succ t) x') (inst2 g (succ t) y') := by
      have h_inst : Δ ⊢[PRAAx] lt (succ t) (succ (sh k)) ⟶
          valLT (inst2 f (succ t) x') (inst2 g (succ t) y') := by
        simpa only [Fm.subst_imp, subst_lt, PTm.subst_succ, subst_valLT, subst_inst2,
          Syn.subst_var, Syn.inst_zero, erv_subst_up_shift, erv_subst_inst_shift,
          Δ, sh, x', y', Syn.shift] using Prf.allE (succ t) h
      exact h_inst.impE hlt_k
    exact valLT_congr (valEq_symm (valEq_of_eq (valSum_succ f (succ t) x')))
      (valEq_symm (valEq_of_eq (valSum_succ g (succ t) y')))
      (valAdd_lt_add ih hlt_t)

theorem valSum_lt_of_lt (f g : PTm 2) (m x y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLT (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] valLT (valSum f m x) (valSum g m y) := by
  have hpos := Common.pos_of_one_le hm
  have h' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift (pred m))) ⟶
      valLT (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))) := by
    ipra_enter [hi] with [hpos] using [subst_valLT, subst_inst2]
    exact h.allOpen.wk.impE (lt_congr (.eqRefl _) hpos.eqSymm hi)
  have he : Γ ⊢[PRAAx] valSum f (succ (pred m)) x ≐ valSum f m x := by
    ipra_congr (valSum f (var 0) (var 1) : PTm 2) with [hpos.eqSymm, .eqRefl x]
  have he' : Γ ⊢[PRAAx] valSum g (succ (pred m)) y ≐ valSum g m y := by
    ipra_congr (valSum g (var 0) (var 1) : PTm 2) with [hpos.eqSymm, .eqRefl y]
  exact valLT_congr (valEq_of_eq he) (valEq_of_eq he')
    (valSum_lt_of_lt_succ f g (pred m) x y h')

theorem valSum_add (f g u : PTm 2) (m x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 u (var 0) (Syn.shift z))
        (valAdd (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] valEq (valSum u m z) (valAdd (valSum f m x) (valSum g m y)) := by
  ipra_induct_upto m using [subst_valSum, subst_valAdd, subst_valEq]
  · exact valEq_trans (valEq_of_eq (valSum_zero u z))
      (valEq_symm (valEq_trans (valAdd_congr (valEq_of_eq (valSum_zero f x)) (valEq_of_eq (valSum_zero g y)))
        (valAdd_zero_left valZero)))
  · ipra_step [ih, hi] using [subst_valSum, subst_valAdd, subst_valEq]
    ipra_scope k sh Δ shifting [x, y, z]
    have hstep := valEq_trans (valEq_of_eq (valSum_succ u k z'))
      (valEq_trans (valAdd_congr ih (h.allOpen.wk2.impE hi))
        (valEq_trans (valAdd_assoc (valSum f k x') (valSum g k y') (valAdd (inst2 f k x') (inst2 g k y')))
          (valEq_trans (valAdd_congr (valEq_refl _)
            (valEq_trans (valEq_symm (valAdd_assoc (valSum g k y') (inst2 f k x') (inst2 g k y')))
              (valEq_trans (valAdd_congr (valAdd_comm (valSum g k y') (inst2 f k x')) (valEq_refl _))
                (valAdd_assoc (inst2 f k x') (valSum g k y') (inst2 g k y')))))
            (valEq_symm (valAdd_assoc (valSum f k x') (inst2 f k x') (valAdd (valSum g k y') (inst2 g k y')))))))
    exact valEq_trans hstep
      (valEq_symm (valAdd_congr (valEq_of_eq (valSum_succ f k x')) (valEq_of_eq (valSum_succ g k y'))))

theorem valSum_const (f : PTm 2) (m x c : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ valEq (inst2 f (var 0) (Syn.shift x)) (Syn.shift c))) :
    Γ ⊢[PRAAx] valEq (valSum f m x) (valNatMul m c) := by
  ipra_induct_upto m using [subst_valSum, subst_valNatMul, subst_valEq]
  · exact valEq_trans (valEq_of_eq (valSum_zero f x)) (valEq_symm (valEq_of_eq (valNatMul_zero c)))
  · ipra_step [ih, hi] using [subst_valSum, subst_valNatMul, subst_valEq]
    ipra_scope k sh Δ shifting [x, c]
    exact valEq_trans (valEq_of_eq (valSum_succ f k x'))
      (valEq_trans (valAdd_congr ih (h.allOpen.wk2.impE hi))
        (valEq_symm (valNatMul_succ k c')))

theorem valSum_isFin (f : PTm 2) (m x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ valIsFin (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] valIsFin (valSum f m x) := by
  ipra_induct_upto m using [subst_valSum, subst_valIsFin]
  · exact .impE (valIsFin_congr (valSum_zero f x).eqSymm) valZero_isFin
  · ipra_step [ih, hi] using [subst_valSum, subst_valIsFin]
    ipra_scope k sh Δ shifting [x]
    exact .impE (valIsFin_congr (valSum_succ f k x').eqSymm)
      (valAdd_isFin ih (h.allOpen.wk2.impE hi))

theorem valSum_mul_left (f g : PTm 2) (c m x y : PTm n)
    (hc : Γ ⊢[PRAAx] valIsFin c)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (valMul (Syn.shift c) (inst2 f (var 0) (Syn.shift x))) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] valEq (valMul c (valSum f m x)) (valSum g m y) := by
  ipra_induct_upto m using [subst_valMul, subst_valSum, subst_valEq]
  · have hl := valEq_trans (valMul_congr (valEq_refl c) (valEq_of_eq (valSum_zero f x)))
      (valEq_trans (valMul_comm c valZero) (valMul_zero_left hc))
    exact valEq_trans hl (valEq_symm (valEq_of_eq (valSum_zero g y)))
  · ipra_step [ih, hi] using [subst_valMul, subst_valSum, subst_valEq]
    ipra_scope k sh Δ shifting [c, x, y]
    have hstep := valEq_trans (valMul_congr (valEq_refl c') (valEq_of_eq (valSum_succ f k x')))
      (valEq_trans (valMul_add_left c' (valSum f k x') (inst2 f k x'))
        (valAdd_congr ih (h.allOpen.wk2.impE hi)))
    exact valEq_trans hstep (valEq_symm (valEq_of_eq (valSum_succ g k y')))

private theorem erv_natMul_valZero (m : PTm n) :
    Γ ⊢[PRAAx] valEq (valNatMul m valZero) valZero :=
  valEq_trans (valNatMul_valFin m zero (le_refl one))
    (valEq_valFin (m * zero) one zero one (le_refl one) (le_refl one) (by ipra_ring))

private theorem erv_eqb_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] eqb a b ≐ one := by
  have hm1 : Γ ⊢[PRAAx] monus a b ≐ zero := (congrMonus (.eqRefl a) h.eqSymm).eqTrans (monus_self a)
  have hm2 : Γ ⊢[PRAAx] monus b a ≐ zero := (congrMonus h.eqSymm (.eqRefl a)).eqTrans (monus_self a)
  exact (congrMonus (.eqRefl one) ((congrAdd hm1 hm2).eqTrans (add_zero zero))).eqTrans
    (Common.monus_one_of_zero (.eqRefl zero))

private theorem erv_eqb_of_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] eqb a b ≐ zero :=
  .orE (Order.lt_or_gt_of_ne h)
    (le_trans (erv_one_le_monus_of_lt Prf.hyp0) (le_add_left (monus b a) (monus a b)))
    (le_trans (erv_one_le_monus_of_lt Prf.hyp0) (le_add_right (monus a b) (monus b a)))

theorem valSum_le_of_mem (f : PTm 2) {j m : PTm n} (x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] valLE (inst2 f j x) (valSum f m x) := by
  have himp : Γ ⊢[PRAAx] lt j m ⟶ valLE (inst2 f j x) (valSum f m x) := by
    ipra_induct m using [subst_lt, subst_valLE, subst_inst2, subst_valSum]
    · ipra_enter [hlt] using [subst_lt, subst_valLE, subst_inst2, subst_valSum]
      exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le _) hlt))
    · ipra_step [ih] using [subst_lt, subst_valLE, subst_inst2, subst_valSum]
      ipra_scope k sh Δ shifting [j, x]
      ipra_enter [hlt] with [ih] using [subst_lt, subst_valLE, subst_inst2, subst_valSum]
      ipra_cases (Order.lt_succ_cases hlt) as [hlt_k, heq_k] with [ih]
      · exact valLE_trans (ih.impE hlt_k)
          (valLE_congr (valEq_refl _) (valEq_symm (valEq_of_eq (valSum_succ f k x')))
            (valAdd_le_left (valSum f k x') (inst2 f k x')))
      · exact valLE_congr (valEq_of_eq (congrInst2 f heq_k.eqSymm (.eqRefl x')))
          (valEq_symm (valEq_of_eq (valSum_succ f k x')))
          (valAdd_le_right (valSum f k x') (inst2 f k x'))
  exact himp.impE hj

/-- Masked summation body replacing index `j = fstT x` by `valZero`. -/
def valSkipBody (f : PTm 2) : PTm 2 :=
  valIte (eqb (var 0) (fstT (var 1))) (inst2 f (var 0) (sndT (var 1))) valZero

private theorem valSkipBody_eval (f : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (valSkipBody f) i (pairT j x) ≐ valIte (eqb i j) (inst2 f i x) valZero := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT j x] (valSkipBody f) ≐ valIte (eqb i j) (inst2 f i x) valZero
  rw [valSkipBody]
  simp only [subst_valIte, subst_inst2, subst_valZero, subst_eqb, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact valIte_congr (Common.congrEqb (.eqRefl i) (fst_pair j x))
    (congrInst2 f (.eqRefl i) (snd_pair j x)) (.eqRefl valZero)

private theorem valSkipBody_at_eq (f : PTm 2) {i j : PTm n} (x : PTm n)
    (heq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] inst2 (valSkipBody f) i (pairT j x) ≐ valZero :=
  (valSkipBody_eval f i j x).eqTrans (valIte_pos _ _ (le_congr (.eqRefl one) (erv_eqb_of_eq heq).eqSymm (le_refl one)))

private theorem valSkipBody_at_ne (f : PTm 2) {i j : PTm n} (x : PTm n)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] inst2 (valSkipBody f) i (pairT j x) ≐ inst2 f i x :=
  (valSkipBody_eval f i j x).eqTrans (valIte_zero _ _ (erv_eqb_of_ne hne))

theorem valSum_split_at (f : PTm 2) {j m : PTm n} (x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] valEq (valSum f m x)
      (valAdd (inst2 f j x) (valSum (valSkipBody f) m (pairT j x))) := by
  have himp : Γ ⊢[PRAAx] lt j m ⟶
      valEq (valSum f m x) (valAdd (inst2 f j x) (valSum (valSkipBody f) m (pairT j x))) := by
    ipra_induct m using [subst_lt, subst_valEq, subst_valSum, subst_valAdd, subst_inst2]
    · ipra_enter [hlt] using [subst_lt, subst_valEq, subst_valSum, subst_valAdd, subst_inst2]
      exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le _) hlt))
    · ipra_step [ih] using [subst_lt, subst_valEq, subst_valSum, subst_valAdd, subst_inst2]
      ipra_scope k sh Δ shifting [j, x]
      ipra_enter [hlt] with [ih] using [subst_lt, subst_valEq, subst_valSum, subst_valAdd, subst_inst2]
      ipra_cases (Order.lt_succ_cases hlt) as [hlt_k, heq_k] with [ih]
      · have ih' := ih.impE hlt_k
        have hne : _ ⊢[PRAAx] neg (k ≐ j') := Order.ne_symm (Common.ne_of_lt hlt_k)
        have hsk := valEq_of_eq (valSkipBody_at_ne f x' hne)
        have h1 := valEq_trans (valEq_of_eq (valSum_succ f k x')) (valAdd_congr ih' (valEq_refl _))
        have h2 := valEq_trans (valAdd_assoc (inst2 f j' x') (valSum (valSkipBody f) k (pairT j' x')) (inst2 f k x'))
          (valAdd_congr (valEq_refl _) (valEq_trans (valAdd_congr (valEq_refl _) (valEq_symm hsk))
            (valEq_symm (valEq_of_eq (valSum_succ (valSkipBody f) k (pairT j' x'))))))
        exact valEq_trans h1 h2
      · have hfk : _ ⊢[PRAAx] valEq (inst2 f k x') (inst2 f j' x') :=
          valEq_of_eq (congrInst2 f heq_k.eqSymm (.eqRefl x'))
        have hsk_zero : _ ⊢[PRAAx] valEq (inst2 (valSkipBody f) k (pairT j' x')) valZero :=
          valEq_of_eq (valSkipBody_at_eq f x' heq_k.eqSymm)
        have hcong : ((j' ≐ k) :: (lt j' (succ k)) :: Δ) ⊢[PRAAx]
            valEq (valSum f k x') (valSum (valSkipBody f) k (pairT j' x')) := by
          refine valSum_congr f (valSkipBody f) k x' (pairT j' x') ?_
          ipra_enter [hi] using [subst_valEq, subst_inst2]
          have hjk : ((lt (var 0) (Syn.subst (fun i => var i.succ) k)) ::
              (Syn.subst (fun i => var i.succ) j' ≐ Syn.subst (fun i => var i.succ) k) ::
              lt (Syn.subst (fun i => var i.succ) j') (succ (Syn.subst (fun i => var i.succ) k)) ::
              List.map Fm.shift Δ) ⊢[PRAAx]
              Syn.subst (fun i => var i.succ) j' ≐ Syn.subst (fun i => var i.succ) k := by
            simpa only [List.map_cons, Fm.shift, Fm.subst_eq, subst_lt, PTm.subst_succ, Syn.shift] using
              (Prf.hyp1 : ((lt (var 0) (Syn.shift k)) ::
                List.map Fm.shift ((j' ≐ k) :: (lt j' (succ k)) :: Δ)) ⊢[PRAAx]
                Fm.shift (j' ≐ k))
          exact valEq_symm (valEq_of_eq (valSkipBody_at_ne f (Syn.shift x')
            (Common.ne_of_lt (lt_congr (.eqRefl (var 0)) hjk.eqSymm hi))))
        have h1 := valEq_trans (valEq_of_eq (valSum_succ f k x'))
          (valEq_trans (valAdd_congr hcong hfk) (valAdd_comm _ (inst2 f j' x')))
        have h2 := valAdd_congr (valEq_refl (inst2 f j' x'))
          (valEq_trans (valEq_symm (valAdd_zero_right _))
            (valEq_trans (valAdd_congr (valEq_refl _) (valEq_symm hsk_zero))
              (valEq_symm (valEq_of_eq (valSum_succ (valSkipBody f) k (pairT j' x'))))))
        exact valEq_trans h1 h2
  exact himp.impE hj

theorem valSum_single_hit (f : PTm 2) {j m : PTm n} (x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (var 0 ≐ Syn.shift j) ⟶ valEq (inst2 f (var 0) (Syn.shift x)) valZero)) :
    Γ ⊢[PRAAx] valEq (valSum f m x) (inst2 f j x) := by
  have hsplit := valSum_split_at f x hj
  have hrest_zero : Γ ⊢[PRAAx] valEq (valSum (valSkipBody f) m (pairT j x)) valZero := by
    refine valEq_trans (valSum_const (valSkipBody f) m (pairT j x) valZero ?_) (erv_natMul_valZero m)
    ipra_enter [hi] using [subst_valEq, subst_inst2]
    have hz' := hz.allOpen.wk.impE hi
    ipra_cases (eq_or_ne (var 0) (Syn.shift j)) as [heq, hne] with [hz']
    · exact valEq_of_eq (valSkipBody_at_eq f (Syn.shift x) heq)
    · exact valEq_trans (valEq_of_eq (valSkipBody_at_ne f (Syn.shift x) hne)) (hz'.impE hne)
  exact valEq_trans hsplit (valEq_trans (valAdd_congr (valEq_refl _) hrest_zero) (valAdd_zero_right _))

theorem valSum_le_add_split (f g : PTm 2) (m x y c : PTm n)
    (hle : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x))))
    (hfin : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valIsFin (inst2 g (var 0) (Syn.shift y))))
    (hsum : Γ ⊢[PRAAx] valLE (valSum f m x) (valAdd (valSum g m y) c)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (inst2 f (var 0) (Syn.shift x)) (valAdd (inst2 g (var 0) (Syn.shift y)) (Syn.shift c))) := by
  ipra_enter [hj] with [hle, hfin, hsum] using
    [subst_lt, subst_valIsFin, subst_valLE, subst_valAdd, subst_valSum, subst_inst2, erv_subst_up_shift]
  ipra_scope j sh Δ shifting [m, x, y, c]
  have hsf := valSum_split_at f x' hj
  have hsg := valSum_split_at g y' hj
  have hmono_rest : Δ ⊢[PRAAx] valLE (valSum (valSkipBody g) m' (pairT j y'))
      (valSum (valSkipBody f) m' (pairT j x')) := by
    refine valSum_mono (valSkipBody g) (valSkipBody f) m' (pairT j y') (pairT j x') ?_
    ipra_enter [hi] using [subst_valLE, subst_inst2]
    have hle' := hle.allOpen.wk.impE hi
    ipra_cases (eq_or_ne (var 0) (Syn.shift j)) as [heq, hne] with [hle']
    · exact valLE_congr (valEq_symm (valEq_of_eq (valSkipBody_at_eq g (Syn.shift y') heq)))
        (valEq_symm (valEq_of_eq (valSkipBody_at_eq f (Syn.shift x') heq))) (valLE_refl valZero)
    · exact valLE_congr (valEq_symm (valEq_of_eq (valSkipBody_at_ne g (Syn.shift y') hne)))
        (valEq_symm (valEq_of_eq (valSkipBody_at_ne f (Syn.shift x') hne))) hle'
  have hfin_rest : Δ ⊢[PRAAx] valIsFin (valSum (valSkipBody g) m' (pairT j y')) := by
    refine valSum_isFin (valSkipBody g) m' (pairT j y') ?_
    ipra_enter [hi] using [subst_valIsFin, subst_inst2]
    have hfin' := hfin.allOpen.wk.impE hi
    ipra_cases (eq_or_ne (var 0) (Syn.shift j)) as [heq, hne] with [hfin']
    · exact .impE (valIsFin_congr (valSkipBody_at_eq g (Syn.shift y') heq).eqSymm) valZero_isFin
    · exact .impE (valIsFin_congr (valSkipBody_at_ne g (Syn.shift y') hne).eqSymm) hfin'
  have hl := valLE_trans (valAdd_mono (valLE_refl (inst2 f j x')) hmono_rest)
    (valLE_congr hsf (valEq_refl _) hsum)
  have hr : Δ ⊢[PRAAx] valLE (valAdd (valSum g m' y') c')
      (valAdd (valAdd (inst2 g j y') c') (valSum (valSkipBody g) m' (pairT j y'))) :=
    (valEq_trans (valAdd_congr hsg (valEq_refl c'))
      (valEq_trans (valAdd_assoc (inst2 g j y') (valSum (valSkipBody g) m' (pairT j y')) c')
        (valEq_trans (valAdd_congr (valEq_refl _) (valAdd_comm _ c'))
          (valEq_symm (valAdd_assoc (inst2 g j y') c' (valSum (valSkipBody g) m' (pairT j y'))))))).andE₁
  exact valAdd_cancel_le_right hfin_rest (valLE_trans hl hr)

/-- Shifted summation body `i ↦ f(m₁ + i, x)` for splitting `∑_{i < m₁ + m₂}`. -/
def valShiftBody (f : PTm 2) : PTm 2 :=
  inst2 f (fstT (var 1) + var 0) (sndT (var 1))

private theorem valShiftBody_eval (f : PTm 2) (m1 i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (valShiftBody f) i (pairT m1 x) ≐ inst2 f (m1 + i) x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT m1 x] (valShiftBody f) ≐ inst2 f (m1 + i) x
  rw [valShiftBody]
  simp only [subst_inst2, PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (congrAdd (fst_pair m1 x) (.eqRefl i)) (snd_pair m1 x)

theorem valSum_shift_split (f : PTm 2) (m1 m2 x : PTm n) :
    Γ ⊢[PRAAx] valEq (valSum f (m1 + m2) x)
      (valAdd (valSum f m1 x) (valSum (valShiftBody f) m2 (pairT m1 x))) := by
  ipra_induct m2 using [subst_valSum, subst_valAdd, subst_valEq, PTm.subst_add]
  · have h0 : Γ ⊢[PRAAx] valSum f (m1 + zero) x ≐ valSum f m1 x := by
      ipra_congr (valSum f (var 0) (var 1) : PTm 2) with [add_zero m1, .eqRefl x]
    exact valEq_trans (valEq_of_eq h0)
      (valEq_symm (valEq_trans (valAdd_congr (valEq_refl _) (valEq_of_eq (valSum_zero (valShiftBody f) (pairT m1 x))))
        (valAdd_zero_right _)))
  · ipra_step [ih] using [subst_valSum, subst_valAdd, subst_valEq, PTm.subst_add]
    ipra_scope k sh Δ shifting [m1, x]
    have hsucc : Δ ⊢[PRAAx] valSum f (m1' + succ k) x' ≐ valSum f (succ (m1' + k)) x' := by
      ipra_congr (valSum f (var 0) (var 1) : PTm 2) with [add_succ m1' k, .eqRefl x']
    have hbody : Δ ⊢[PRAAx] valEq (inst2 (valShiftBody f) k (pairT m1' x')) (inst2 f (m1' + k) x') :=
      valEq_of_eq (valShiftBody_eval f m1' k x')
    have h1 := valEq_trans (valEq_of_eq (hsucc.eqTrans (valSum_succ f (m1' + k) x')))
      (valAdd_congr ih (valEq_symm hbody))
    have h2 := valEq_trans (valAdd_assoc (Γ := Δ) (valSum f m1' x') (valSum (valShiftBody f) k (pairT m1' x'))
        (inst2 (valShiftBody f) k (pairT m1' x')))
      (valAdd_congr (valEq_refl _) (valEq_symm (valEq_of_eq (valSum_succ (valShiftBody f) k (pairT m1' x')))))
    exact valEq_trans h1 h2

private def valInst3 (body : PTm 3) (a b c : PTm n) : PTm n :=
  Syn.subst ![a, b, c] body

private theorem subst_valInst3 {n m : ℕ} (σ : Fin n → PTm m) (body : PTm 3) (a b c : PTm n) :
    Syn.subst σ (valInst3 body a b c) =
      valInst3 body (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) := by
  simp only [valInst3, Syn.subst_subst]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem congrValInst3 (body : PTm 3) {a a' b b' c c' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] valInst3 body a b c ≐ valInst3 body a' b' c' :=
  Prf.eqCongr body fun j => by fin_cases j <;> first | exact ha | exact hb | exact hc

/-- Inner summand `j ↦ H(i, j, z)` with `x = pairT i z`. -/
def valSwapInnerR (H : PTm 3) : PTm 2 :=
  valInst3 H (fstT (var 1)) (var 0) (sndT (var 1))

/-- Outer summand `i ↦ ∑_{j < m₂} H(i, j, z)` with `x = pairT m₂ z`. -/
def valSwapOuterL (H : PTm 3) : PTm 2 :=
  valSum (valSwapInnerR H) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

/-- Inner summand `i ↦ H(i, j, z)` with `x = pairT j z`. -/
def valSwapInnerC (H : PTm 3) : PTm 2 :=
  valInst3 H (var 0) (fstT (var 1)) (sndT (var 1))

/-- Outer summand `j ↦ ∑_{i < m₁} H(i, j, z)` with `x = pairT m₁ z`. -/
def valSwapOuterR (H : PTm 3) : PTm 2 :=
  valSum (valSwapInnerC H) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private theorem valSwapInnerR_eval (H : PTm 3) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valSwapInnerR H) j (pairT i z) ≐ valInst3 H i j z := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT i z] (valSwapInnerR H) ≐ valInst3 H i j z
  rw [valSwapInnerR]
  simp only [subst_valInst3, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrValInst3 H (fst_pair i z) (.eqRefl j) (snd_pair i z)

private theorem valSwapOuterL_eval (H : PTm 3) (i m2 z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valSwapOuterL H) i (pairT m2 z) ≐
      valSum (valSwapInnerR H) m2 (pairT i z) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT m2 z] (valSwapOuterL H) ≐
    valSum (valSwapInnerR H) m2 (pairT i z)
  rw [valSwapOuterL]
  simp only [subst_valSum, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Γ ⊢[PRAAx] fstT (pairT m2 z) ≐ m2 := fst_pair m2 z
  have h2 : Γ ⊢[PRAAx] pairT i (sndT (pairT m2 z)) ≐ pairT i z := congrPairT (.eqRefl i) (snd_pair m2 z)
  ipra_congr (valSum (valSwapInnerR H) (var 0) (var 1) : PTm 2) with [h1, h2]

private theorem valSwapInnerC_eval (H : PTm 3) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valSwapInnerC H) i (pairT j z) ≐ valInst3 H i j z := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT j z] (valSwapInnerC H) ≐ valInst3 H i j z
  rw [valSwapInnerC]
  simp only [subst_valInst3, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrValInst3 H (.eqRefl i) (fst_pair j z) (snd_pair j z)

private theorem valSwapOuterR_eval (H : PTm 3) (j m1 z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valSwapOuterR H) j (pairT m1 z) ≐
      valSum (valSwapInnerC H) m1 (pairT j z) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT m1 z] (valSwapOuterR H) ≐
    valSum (valSwapInnerC H) m1 (pairT j z)
  rw [valSwapOuterR]
  simp only [subst_valSum, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Γ ⊢[PRAAx] fstT (pairT m1 z) ≐ m1 := fst_pair m1 z
  have h2 : Γ ⊢[PRAAx] pairT j (sndT (pairT m1 z)) ≐ pairT j z := congrPairT (.eqRefl j) (snd_pair m1 z)
  ipra_congr (valSum (valSwapInnerC H) (var 0) (var 1) : PTm 2) with [h1, h2]

theorem valSum_swap (H : PTm 3) (m1 m2 z : PTm n) :
    Γ ⊢[PRAAx] valEq
      (valSum (valSwapOuterL H) m1 (pairT m2 z))
      (valSum (valSwapOuterR H) m2 (pairT m1 z)) := by
  ipra_induct m1 using [subst_valSum, subst_valEq]
  · have hzero : Γ ⊢[PRAAx] valEq (valSum (valSwapOuterL H) zero (pairT m2 z)) valZero :=
      valEq_of_eq (valSum_zero (valSwapOuterL H) (pairT m2 z))
    have hconst : Γ ⊢[PRAAx] valEq (valSum (valSwapOuterR H) m2 (pairT zero z)) valZero := by
      refine valEq_trans (valSum_const (valSwapOuterR H) m2 (pairT zero z) valZero ?_) (erv_natMul_valZero m2)
      ipra_enter [hj] using [subst_valEq, subst_inst2]
      exact valEq_trans (valEq_of_eq (valSwapOuterR_eval H (var 0) zero (Syn.shift z)))
        (valEq_of_eq (valSum_zero (valSwapInnerC H) _))
    exact valEq_trans hzero (valEq_symm hconst)
  · ipra_step [ih] using [subst_valSum, subst_valEq]
    ipra_scope k sh Δ shifting [m2, z]
    have hlhs := valEq_trans (valEq_of_eq (valSum_succ (valSwapOuterL H) k (pairT m2' z')))
      (valAdd_congr ih (valEq_of_eq (valSwapOuterL_eval H k m2' z')))
    have hrhs : Δ ⊢[PRAAx] valEq
        (valSum (valSwapOuterR H) m2' (pairT (succ k) z'))
        (valAdd (valSum (valSwapOuterR H) m2' (pairT k z')) (valSum (valSwapInnerR H) m2' (pairT k z'))) := by
      refine valSum_add (valSwapOuterR H) (valSwapInnerR H) (valSwapOuterR H) m2' (pairT k z') (pairT k z') (pairT (succ k) z') ?_
      ipra_enter [hj] using [subst_valEq, subst_valAdd, subst_inst2]
      exact valEq_trans
        (valEq_trans (valEq_of_eq (valSwapOuterR_eval H (var 0) (succ (Syn.shift k)) (Syn.shift z')))
          (valEq_of_eq (valSum_succ (valSwapInnerC H) (Syn.shift k) (pairT (var 0) (Syn.shift z')))))
        (valEq_symm (valAdd_congr
          (valEq_of_eq (valSwapOuterR_eval H (var 0) (Syn.shift k) (Syn.shift z')))
          (valEq_of_eq ((valSwapInnerR_eval H (Syn.shift k) (var 0) (Syn.shift z')).eqTrans
            (valSwapInnerC_eval H (Syn.shift k) (var 0) (Syn.shift z')).eqSymm))))
    exact valEq_trans hlhs (valEq_symm hrhs)

/-! ## Section 4: Constructive Bounded `valArgmin`, `valArgmax` & `valFirstLE` -/

private def valArgminStep (f : PTm 2) : PTm 3 :=
  valIte (valLEBool (inst2 f (var 1) (var 2)) (inst2 f (var 0) (var 2))) (var 1) (var 0)

/-- Constructive index `j < m` (when `1 ≤ m`) minimizing `i ↦ f(i, x)` over `i < m` (least such index on ties). -/
def valArgmin (f : PTm 2) (m x : PTm n) : PTm n :=
  ap2 (rec2 zero (valArgminStep f)) m x

ipra_subst valArgmin

theorem valArgmin_zero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] valArgmin f zero x ≐ zero := by
  simpa [valArgmin] using rec2_zero (Γ := Γ) zero (valArgminStep f) x

theorem valArgmin_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] valArgmin f (succ k) x ≐
      valIte (valLEBool (inst2 f (valArgmin f k x) x) (inst2 f k x)) (valArgmin f k x) k := by
  have h := rec2_succ (Γ := Γ) zero (valArgminStep f) k x
  simp only [valArgminStep, subst_valIte, subst_valLEBool, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  exact h

private theorem valArgmin_lt_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] lt (valArgmin f (succ k) x) (succ k) := by
  ipra_induct k using [subst_lt, subst_valArgmin, PTm.subst_succ]
  · have hres : Γ ⊢[PRAAx] valArgmin f (succ zero) x ≐ zero :=
      (valArgmin_succ f zero x).eqTrans
        ((valIte_zero (valArgmin f zero x) zero
          (valLEBool_zero_of_le (valEq_of_eq (congrInst2 f (valArgmin_zero f x) (.eqRefl x))).andE₁)).eqTrans
          (valArgmin_zero f x))
    exact lt_congr hres.eqSymm (.eqRefl (succ zero)) (Order.lt_succ_of_le (zero_le zero))
  · ipra_step [ih] using [subst_lt, subst_valArgmin, PTm.subst_succ]
    ipra_scope t sh Δ shifting [x]
    have hs := valArgmin_succ (Γ := Δ) f (succ t) x'
    ipra_cases (valLE_or_valLT (inst2 f (valArgmin f (succ t) x') x') (inst2 f (succ t) x')) as [hle_v, hlt_v] with [hs, ih]
    · have hres := hs.eqTrans (valIte_zero _ _ (valLEBool_zero_of_le hle_v))
      exact lt_congr hres.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_of_lt ih))
    · have hres := hs.eqTrans (valIte_pos _ _
        (le_congr (.eqRefl one) (valLEBool_one_of_lt hlt_v).eqSymm (le_refl one)))
      exact lt_congr hres.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_refl (succ t)))

theorem valArgmin_lt (f : PTm 2) {m : PTm n} (x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (valArgmin f m x) m := by
  have hpos := Common.pos_of_one_le hm
  have he : Γ ⊢[PRAAx] valArgmin f (succ (pred m)) x ≐ valArgmin f m x := by
    ipra_congr (valArgmin f (var 0) (var 1) : PTm 2) with [hpos.eqSymm, .eqRefl x]
  exact lt_congr he hpos.eqSymm (valArgmin_lt_succ f (pred m) x)

private theorem valArgmin_le_succ (f : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] lt i (succ k) ⟶ valLE (inst2 f (valArgmin f (succ k) x) x) (inst2 f i x) := by
  ipra_induct k using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmin]
  · ipra_enter [hi] using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmin]
    have hi0 : ((lt i (succ zero)) :: Γ) ⊢[PRAAx] i ≐ zero := .orE (Order.lt_succ_cases hi)
      (.botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le i) Prf.hyp0))) Prf.hyp0
    have harg : ((lt i (succ zero)) :: Γ) ⊢[PRAAx] valArgmin f (succ zero) x ≐ zero :=
      (valArgmin_succ f zero x).eqTrans
        ((valIte_zero _ _
          (valLEBool_zero_of_le (valEq_of_eq (congrInst2 f (valArgmin_zero f x) (.eqRefl x))).andE₁)).eqTrans
          (valArgmin_zero f x))
    exact valLE_congr (valEq_of_eq (congrInst2 f harg.eqSymm (.eqRefl x)))
      (valEq_of_eq (congrInst2 f hi0.eqSymm (.eqRefl x))) (valLE_refl _)
  · ipra_step [ih] using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmin]
    ipra_scope t sh Δ shifting [i, x]
    ipra_enter [hi] with [ih] using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmin]
    have hs := valArgmin_succ (Γ := (lt i' (succ (succ t)) :: Δ)) f (succ t) x'
    ipra_cases (Order.lt_succ_cases hi) as [hlt_t, heq_t] with [ih, hs]
    · have ih' := ih.impE hlt_t
      ipra_cases (valLE_or_valLT (inst2 f (valArgmin f (succ t) x') x') (inst2 f (succ t) x')) as [hle_v, hlt_v] with [hs, ih']
      · have hres := hs.eqTrans (valIte_zero _ _ (valLEBool_zero_of_le hle_v))
        exact valLE_congr (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x')))) (valEq_refl _) ih'
      · have hres := hs.eqTrans (valIte_pos _ _
          (le_congr (.eqRefl one) (valLEBool_one_of_lt hlt_v).eqSymm (le_refl one)))
        exact valLE_congr (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x')))) (valEq_refl _)
          (valLE_trans (valLE_of_valLT hlt_v) ih')
    · ipra_cases (valLE_or_valLT (inst2 f (valArgmin f (succ t) x') x') (inst2 f (succ t) x')) as [hle_v, hlt_v] with [hs, heq_t]
      · have hres := hs.eqTrans (valIte_zero _ _ (valLEBool_zero_of_le hle_v))
        exact valLE_congr (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x'))))
          (valEq_of_eq (congrInst2 f heq_t.eqSymm (.eqRefl x'))) hle_v
      · have hres := hs.eqTrans (valIte_pos _ _
          (le_congr (.eqRefl one) (valLEBool_one_of_lt hlt_v).eqSymm (le_refl one)))
        exact valLE_congr (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x'))))
          (valEq_of_eq (congrInst2 f heq_t.eqSymm (.eqRefl x'))) (valLE_refl _)

theorem valArgmin_le (f : PTm 2) {i m : PTm n} (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLE (inst2 f (valArgmin f m x) x) (inst2 f i x) := by
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le i) hi
  have hpos := Common.pos_of_one_le hm
  have he : Γ ⊢[PRAAx] valArgmin f (succ (pred m)) x ≐ valArgmin f m x := by
    ipra_congr (valArgmin f (var 0) (var 1) : PTm 2) with [hpos.eqSymm, .eqRefl x]
  exact valLE_congr (valEq_of_eq (congrInst2 f he (.eqRefl x))) (valEq_refl _)
    ((valArgmin_le_succ f i (pred m) x).impE (lt_congr (.eqRefl i) hpos hi))

private theorem valArgmin_strict_before_succ (f : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] lt i (valArgmin f (succ k) x) ⟶
      valLT (inst2 f (valArgmin f (succ k) x) x) (inst2 f i x) := by
  ipra_induct k using [subst_lt, PTm.subst_succ, subst_valLT, subst_inst2, subst_valArgmin]
  · ipra_enter [hi] using [subst_lt, PTm.subst_succ, subst_valLT, subst_inst2, subst_valArgmin]
    have harg : ((lt i (valArgmin f (succ zero) x)) :: Γ) ⊢[PRAAx] valArgmin f (succ zero) x ≐ zero :=
      (valArgmin_succ f zero x).eqTrans
        ((valIte_zero _ _
          (valLEBool_zero_of_le (valEq_of_eq (congrInst2 f (valArgmin_zero f x) (.eqRefl x))).andE₁)).eqTrans
          (valArgmin_zero f x))
    exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le i) (lt_congr (.eqRefl i) harg hi)))
  · ipra_step [ih] using [subst_lt, PTm.subst_succ, subst_valLT, subst_inst2, subst_valArgmin]
    ipra_scope t sh Δ shifting [i, x]
    ipra_enter [hi] with [ih] using [subst_lt, PTm.subst_succ, subst_valLT, subst_inst2, subst_valArgmin]
    have hs := valArgmin_succ (Γ := (lt i' (valArgmin f (succ (succ t)) x') :: Δ)) f (succ t) x'
    ipra_cases (valLE_or_valLT (inst2 f (valArgmin f (succ t) x') x') (inst2 f (succ t) x')) as [hle_v, hlt_v] with [hs, ih, hi]
    · have hres := hs.eqTrans (valIte_zero _ _ (valLEBool_zero_of_le hle_v))
      exact valLT_congr (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x')))) (valEq_refl _)
        (ih.impE (lt_congr (.eqRefl i') hres hi))
    · have hres := hs.eqTrans (valIte_pos _ _
        (le_congr (.eqRefl one) (valLEBool_one_of_lt hlt_v).eqSymm (le_refl one)))
      exact valLT_congr (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x')))) (valEq_refl _)
        (valLT_of_lt_of_le hlt_v ((valArgmin_le_succ f i' t x').impE (lt_congr (.eqRefl i') hres hi)))

theorem valArgmin_strict_before (f : PTm 2) {i m : PTm n} (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (valArgmin f m x)) :
    Γ ⊢[PRAAx] valLT (inst2 f (valArgmin f m x) x) (inst2 f i x) := by
  ipra_cases (zero_or_succ m) as [hm0, hms] with [hi]
  · have harg : ((m ≐ zero) :: Γ) ⊢[PRAAx] valArgmin f m x ≐ zero := by
      have hc : ((m ≐ zero) :: Γ) ⊢[PRAAx] valArgmin f m x ≐ valArgmin f zero x := by
        ipra_congr (valArgmin f (var 0) (var 1) : PTm 2) with [hm0, .eqRefl x]
      exact hc.eqTrans (valArgmin_zero f x)
    exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le i) (lt_congr (.eqRefl i) harg hi)))
  · have harg : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] valArgmin f m x ≐ valArgmin f (succ (pred m)) x := by
      ipra_congr (valArgmin f (var 0) (var 1) : PTm 2) with [hms, .eqRefl x]
    exact valLT_congr (valEq_of_eq (congrInst2 f harg.eqSymm (.eqRefl x))) (valEq_refl _)
      ((valArgmin_strict_before_succ f i (pred m) x).impE (lt_congr (.eqRefl i) harg hi))

theorem valArgmin_avg_le (f : PTm 2) {m : PTm n} (x δ : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hle : Γ ⊢[PRAAx] valLE (valSum f m x) (valNatMul m δ)) :
    Γ ⊢[PRAAx] valLE (inst2 f (valArgmin f m x) x) δ := by
  have hconst : Γ ⊢[PRAAx] valEq (valSum (var 1) m (inst2 f (valArgmin f m x) x))
      (valNatMul m (inst2 f (valArgmin f m x) x)) := by
    refine valSum_const (var 1) m (inst2 f (valArgmin f m x) x) (inst2 f (valArgmin f m x) x) ?_
    ipra_enter [_hi] using [subst_valEq, subst_inst2]
    exact valEq_refl _
  have hlower : Γ ⊢[PRAAx] valLE (valSum (var 1) m (inst2 f (valArgmin f m x) x)) (valSum f m x) := by
    refine valSum_mono (var 1) f m (inst2 f (valArgmin f m x) x) x ?_
    ipra_enter [hi] using [subst_valLE, subst_inst2]
    simpa only [inst2, Syn.shift, subst_inst2, subst_valArgmin, Syn.subst_var,
      Matrix.cons_val_one, Matrix.cons_val_zero] using valArgmin_le f (Syn.shift x) hi
  exact valNatMul_cancel_le hm
    (valLE_trans (valLE_congr hconst (valEq_refl _) hlower) hle)

private def valArgmaxStep (f : PTm 2) : PTm 3 :=
  valIte (valLEBool (inst2 f (var 0) (var 2)) (inst2 f (var 1) (var 2))) (var 1) (var 0)

/-- Constructive index `j < m` (when `1 ≤ m`) maximizing `i ↦ f(i, x)` over `i < m` (least such index on ties). -/
def valArgmax (f : PTm 2) (m x : PTm n) : PTm n :=
  ap2 (rec2 zero (valArgmaxStep f)) m x

ipra_subst valArgmax

theorem valArgmax_zero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] valArgmax f zero x ≐ zero := by
  simpa [valArgmax] using rec2_zero (Γ := Γ) zero (valArgmaxStep f) x

theorem valArgmax_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] valArgmax f (succ k) x ≐
      valIte (valLEBool (inst2 f k x) (inst2 f (valArgmax f k x) x)) (valArgmax f k x) k := by
  have h := rec2_succ (Γ := Γ) zero (valArgmaxStep f) k x
  simp only [valArgmaxStep, subst_valIte, subst_valLEBool, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  exact h

private theorem valArgmax_lt_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] lt (valArgmax f (succ k) x) (succ k) := by
  ipra_induct k using [subst_lt, subst_valArgmax, PTm.subst_succ]
  · have hres : Γ ⊢[PRAAx] valArgmax f (succ zero) x ≐ zero :=
      (valArgmax_succ f zero x).eqTrans
        ((valIte_zero (valArgmax f zero x) zero
          (valLEBool_zero_of_le (valEq_of_eq (congrInst2 f (valArgmax_zero f x).eqSymm (.eqRefl x))).andE₁)).eqTrans
          (valArgmax_zero f x))
    exact lt_congr hres.eqSymm (.eqRefl (succ zero)) (Order.lt_succ_of_le (zero_le zero))
  · ipra_step [ih] using [subst_lt, subst_valArgmax, PTm.subst_succ]
    ipra_scope t sh Δ shifting [x]
    have hs := valArgmax_succ (Γ := Δ) f (succ t) x'
    ipra_cases (valLE_or_valLT (inst2 f (succ t) x') (inst2 f (valArgmax f (succ t) x') x')) as [hle_v, hlt_v] with [hs, ih]
    · have hres := hs.eqTrans (valIte_zero _ _ (valLEBool_zero_of_le hle_v))
      exact lt_congr hres.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_of_lt ih))
    · have hres := hs.eqTrans (valIte_pos _ _
        (le_congr (.eqRefl one) (valLEBool_one_of_lt hlt_v).eqSymm (le_refl one)))
      exact lt_congr hres.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_refl (succ t)))

theorem valArgmax_lt (f : PTm 2) {m : PTm n} (x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (valArgmax f m x) m := by
  have hpos := Common.pos_of_one_le hm
  have he : Γ ⊢[PRAAx] valArgmax f (succ (pred m)) x ≐ valArgmax f m x := by
    ipra_congr (valArgmax f (var 0) (var 1) : PTm 2) with [hpos.eqSymm, .eqRefl x]
  exact lt_congr he hpos.eqSymm (valArgmax_lt_succ f (pred m) x)

private theorem valArgmax_ge_succ (f : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] lt i (succ k) ⟶ valLE (inst2 f i x) (inst2 f (valArgmax f (succ k) x) x) := by
  ipra_induct k using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmax]
  · ipra_enter [hi] using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmax]
    have hi0 : ((lt i (succ zero)) :: Γ) ⊢[PRAAx] i ≐ zero := .orE (Order.lt_succ_cases hi)
      (.botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le i) Prf.hyp0))) Prf.hyp0
    have harg : ((lt i (succ zero)) :: Γ) ⊢[PRAAx] valArgmax f (succ zero) x ≐ zero :=
      (valArgmax_succ f zero x).eqTrans
        ((valIte_zero _ _
          (valLEBool_zero_of_le (valEq_of_eq (congrInst2 f (valArgmax_zero f x).eqSymm (.eqRefl x))).andE₁)).eqTrans
          (valArgmax_zero f x))
    exact valLE_congr (valEq_of_eq (congrInst2 f hi0.eqSymm (.eqRefl x)))
      (valEq_of_eq (congrInst2 f harg.eqSymm (.eqRefl x))) (valLE_refl _)
  · ipra_step [ih] using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmax]
    ipra_scope t sh Δ shifting [i, x]
    ipra_enter [hi] with [ih] using [subst_lt, PTm.subst_succ, subst_valLE, subst_inst2, subst_valArgmax]
    have hs := valArgmax_succ (Γ := (lt i' (succ (succ t)) :: Δ)) f (succ t) x'
    ipra_cases (Order.lt_succ_cases hi) as [hlt_t, heq_t] with [ih, hs]
    · have ih' := ih.impE hlt_t
      ipra_cases (valLE_or_valLT (inst2 f (succ t) x') (inst2 f (valArgmax f (succ t) x') x')) as [hle_v, hlt_v] with [hs, ih']
      · have hres := hs.eqTrans (valIte_zero _ _ (valLEBool_zero_of_le hle_v))
        exact valLE_congr (valEq_refl _) (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x')))) ih'
      · have hres := hs.eqTrans (valIte_pos _ _
          (le_congr (.eqRefl one) (valLEBool_one_of_lt hlt_v).eqSymm (le_refl one)))
        exact valLE_congr (valEq_refl _) (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x'))))
          (valLE_trans ih' (valLE_of_valLT hlt_v))
    · ipra_cases (valLE_or_valLT (inst2 f (succ t) x') (inst2 f (valArgmax f (succ t) x') x')) as [hle_v, hlt_v] with [hs, heq_t]
      · have hres := hs.eqTrans (valIte_zero _ _ (valLEBool_zero_of_le hle_v))
        exact valLE_congr (valEq_of_eq (congrInst2 f heq_t.eqSymm (.eqRefl x')))
          (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x')))) hle_v
      · have hres := hs.eqTrans (valIte_pos _ _
          (le_congr (.eqRefl one) (valLEBool_one_of_lt hlt_v).eqSymm (le_refl one)))
        exact valLE_congr (valEq_of_eq (congrInst2 f heq_t.eqSymm (.eqRefl x')))
          (valEq_symm (valEq_of_eq (congrInst2 f hres (.eqRefl x')))) (valLE_refl _)

theorem valArgmax_ge (f : PTm 2) {i m : PTm n} (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLE (inst2 f i x) (inst2 f (valArgmax f m x) x) := by
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le i) hi
  have hpos := Common.pos_of_one_le hm
  have he : Γ ⊢[PRAAx] valArgmax f (succ (pred m)) x ≐ valArgmax f m x := by
    ipra_congr (valArgmax f (var 0) (var 1) : PTm 2) with [hpos.eqSymm, .eqRefl x]
  exact valLE_congr (valEq_refl _) (valEq_of_eq (congrInst2 f he (.eqRefl x)))
    ((valArgmax_ge_succ f i (pred m) x).impE (lt_congr (.eqRefl i) hpos hi))

theorem valArgmax_avg_ge (f : PTm 2) {m : PTm n} (x δ : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hle : Γ ⊢[PRAAx] valLE (valNatMul m δ) (valSum f m x)) :
    Γ ⊢[PRAAx] valLE δ (inst2 f (valArgmax f m x) x) := by
  have hconst : Γ ⊢[PRAAx] valEq (valSum (var 1) m (inst2 f (valArgmax f m x) x))
      (valNatMul m (inst2 f (valArgmax f m x) x)) := by
    refine valSum_const (var 1) m (inst2 f (valArgmax f m x) x) (inst2 f (valArgmax f m x) x) ?_
    ipra_enter [_hi] using [subst_valEq, subst_inst2]
    exact valEq_refl _
  have hupper : Γ ⊢[PRAAx] valLE (valSum f m x) (valSum (var 1) m (inst2 f (valArgmax f m x) x)) := by
    refine valSum_mono f (var 1) m x (inst2 f (valArgmax f m x) x) ?_
    ipra_enter [hi] using [subst_valLE, subst_inst2]
    simpa only [inst2, Syn.shift, subst_inst2, subst_valArgmax, Syn.subst_var,
      Matrix.cons_val_one, Matrix.cons_val_zero] using valArgmax_ge f (Syn.shift x) hi
  exact valNatMul_cancel_le hm
    (valLE_trans hle (valLE_congr (valEq_refl _) hconst hupper))

private def valFirstLEBody (f g : PTm 2) : PTm 2 :=
  valLEBool (inst2 f (var 0) (fstT (var 1))) (inst2 g (var 0) (sndT (var 1)))

private theorem valFirstLEBody_eval (f g : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (valFirstLEBody f g) i (pairT x y) ≐ valLEBool (inst2 f i x) (inst2 g i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x y] (valFirstLEBody f g) ≐ valLEBool (inst2 f i x) (inst2 g i y)
  rw [valFirstLEBody]
  simp only [subst_valLEBool, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := congrInst2 (Γ := Γ) f (.eqRefl i) (fst_pair x y)
  have h2 := congrInst2 (Γ := Γ) g (.eqRefl i) (snd_pair x y)
  ipra_congr (valLEBool (var 0) (var 1) : PTm 2) with [h1, h2]

/-- First index `j < m` satisfying `valLE (inst2 f j x) (inst2 g j y)` (or `m` if none exists). -/
def valFirstLE (f g : PTm 2) (m x y : PTm n) : PTm n :=
  mu (valFirstLEBody f g) m (pairT x y)

ipra_subst valFirstLE [mu]

theorem valFirstLE_le (f g : PTm 2) (m x y : PTm n) :
    Γ ⊢[PRAAx] le (valFirstLE f g m x y) m :=
  (search_spec (f := valFirstLEBody f g) m zero (pairT x y)).andE₁

theorem valFirstLE_minimal (f g : PTm 2) {i m : PTm n} (x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (valFirstLE f g m x y)) :
    Γ ⊢[PRAAx] valLT (inst2 g i y) (inst2 f i x) := by
  have hne := LeanProofs.IPRA.Search.search_minimal hi
  have hev := valFirstLEBody_eval (Γ := Γ) f g i x y
  have hneb : Γ ⊢[PRAAx] neg (valLEBool (inst2 f i x) (inst2 g i y) ≐ zero) :=
    .impI (.impE hne.wk (hev.wk.eqTrans Prf.hyp0))
  ipra_cases (valLEBool_zero_or_one (inst2 f i x) (inst2 g i y)) as [hb0, hb1] with [hneb]
  · exact .botE _ (.impE hneb hb0)
  · exact valLT_of_valLEBool_pos (le_congr (.eqRefl one) hb1.eqSymm (le_refl one))

theorem valFirstLE_of_sum_le (f g : PTm 2) {m : PTm n} (x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hle : Γ ⊢[PRAAx] valLE (valSum f m x) (valSum g m y)) :
    Γ ⊢[PRAAx] lt (valFirstLE f g m x y) m ⋏
      valLE (inst2 f (valFirstLE f g m x y) x) (inst2 g (valFirstLE f g m x y) y) := by
  have hspec : Γ ⊢[PRAAx] le (valFirstLE f g m x y) m ⋏
      ((lt (valFirstLE f g m x y) m ⟶ (inst2 (valFirstLEBody f g) (valFirstLE f g m x y) (pairT x y) ≐ zero)) ⋏
       (lt zero (valFirstLE f g m x y) ⟶ neg (inst2 (valFirstLEBody f g) zero (pairT x y) ≐ zero))) :=
    search_spec (f := valFirstLEBody f g) m zero (pairT x y)
  ipra_cases (lt_or_eq_of_le hspec.andE₁) as [hj_lt, hj_eq] with [hm, hle, hspec]
  · have hfound := hspec.andE₂.andE₁.impE hj_lt
    have hbool : ((lt (valFirstLE f g m x y) m) :: Γ) ⊢[PRAAx]
        valLEBool (inst2 f (valFirstLE f g m x y) x) (inst2 g (valFirstLE f g m x y) y) ≐ zero :=
      (valFirstLEBody_eval f g (valFirstLE f g m x y) x y).eqSymm.eqTrans hfound
    exact .andI hj_lt (valLE_of_valLEBool_zero hbool)
  · have hall : ((valFirstLE f g m x y ≐ m) :: Γ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
        valLT (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x))) := by
      ipra_enter [hi] with [hj_eq] using [subst_valLT, subst_inst2, subst_valFirstLE]
      exact valFirstLE_minimal f g (Syn.shift x) (Syn.shift y) (lt_congr (.eqRefl (var 0)) hj_eq.eqSymm hi)
    have hsum_lt := valSum_lt_of_lt g f m y x hm hall
    exact .botE _ (valLE_and_valLT_absurd hle hsum_lt)

theorem valFirstLE_of_sum_lt (f g : PTm 2) {m : PTm n} (x y : PTm n)
    (hlt : Γ ⊢[PRAAx] valLT (valSum f m x) (valSum g m y)) :
    Γ ⊢[PRAAx] lt (valFirstLE f g m x y) m ⋏
      valLE (inst2 f (valFirstLE f g m x y) x) (inst2 g (valFirstLE f g m x y) y) := by
  have hm : Γ ⊢[PRAAx] le one m := by
    ipra_cases (zero_or_succ m) as [hm0, hms] with [hlt]
    · have hf0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] valSum f m x ≐ valZero := by
        have he : ((m ≐ zero) :: Γ) ⊢[PRAAx] valSum f m x ≐ valSum f zero x := by
          ipra_congr (valSum f (var 0) (var 1) : PTm 2) with [hm0, .eqRefl x]
        exact he.eqTrans (valSum_zero f x)
      have hg0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] valSum g m y ≐ valZero := by
        have he : ((m ≐ zero) :: Γ) ⊢[PRAAx] valSum g m y ≐ valSum g zero y := by
          ipra_congr (valSum g (var 0) (var 1) : PTm 2) with [hm0, .eqRefl y]
        exact he.eqTrans (valSum_zero g y)
      have hbot := valLT_congr (valEq_of_eq hf0) (valEq_of_eq hg0) hlt
      exact .botE _ (valLE_and_valLT_absurd (valLE_refl valZero) hbot)
    · exact Order.zero_lt_of_eq_succ hms
  exact valFirstLE_of_sum_le f g x y hm (valLE_of_valLT hlt)

end LeanProofs.IPRA.Analysis.Polynomials.Valuations

