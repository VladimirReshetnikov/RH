import IPRADerivations.Core.Division
import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.BinderTactics

/-! # Packing two equal-length words and an auxiliary index

A length at most d selects two words in bases r and d. The extra
radix digit in each reserved width also handles empty alphabets.
Decoding followed by packing recovers every natural index. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.PairedWords

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def span (r d : PTm n) := pw (succ r) d
ipra_subst span

def horizon (r d U : PTm n) :=
  span d U * (span r d * (span d d * succ d))
ipra_subst horizon [subst_span]

/-- Keep the length explicit so trailing zero digits are recoverable. -/
def tag (r d U L E J z : PTm n) :=
  span d U * (span r d * (span d d * L + J) + E) + z
ipra_subst tag [subst_span]

def letter (d U i : PTm n) := rem i (span d U)
def labels (r d U i : PTm n) := rem (quo i (span d U)) (span r d)
def powers (r d U i : PTm n) := rem (quo (quo i (span d U)) (span r d)) (span d d)
def blocks (r d U i : PTm n) := quo (quo (quo i (span d U)) (span r d)) (span d d)
ipra_subst letter [subst_span]
ipra_subst labels [subst_span]
ipra_subst powers [subst_span]
ipra_subst blocks [subst_span]

theorem span_positive (r d : PTm n) : Γ ⊢[PRAAx] le one (span r d) :=
  pw_one_le (Common.one_le_succ r) d

theorem span_bound (r d L : PTm n) (hL : Γ ⊢[PRAAx] le L d) :
    Γ ⊢[PRAAx] le (pw r L) (span r d) :=
  le_trans (pw_le_pw L (le_succ_self _)) (pw_le_pw_exp (Common.one_le_succ r) hL)

theorem fits_span (r d L E : PTm n) (hL : Γ ⊢[PRAAx] le L d)
    (hE : Γ ⊢[PRAAx] lt E (pw r L)) : Γ ⊢[PRAAx] lt E (span r d) :=
  lt_of_lt_of_le hE (span_bound _ _ _ hL)

private theorem slot_bound {x y a b : PTm n} (hx : Γ ⊢[PRAAx] lt x a)
    (hy : Γ ⊢[PRAAx] lt y b) : Γ ⊢[PRAAx] lt (a*y+x) (a*b) :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _) (Order.mul_add_lt_mul hy hx)

theorem tag_bound (r d U L E J z : PTm n) (hL : Γ ⊢[PRAAx] le L d)
    (hE : Γ ⊢[PRAAx] lt E (pw r L)) (hJ : Γ ⊢[PRAAx] lt J (pw d L))
    (hz : Γ ⊢[PRAAx] lt z (span d U)) :
    Γ ⊢[PRAAx] lt (tag r d U L E J z) (horizon r d U) :=
  slot_bound hz (slot_bound (fits_span _ _ _ _ hL hE)
    (slot_bound (fits_span _ _ _ _ hL hJ) ((succ_monus_succ _ _).eqTrans hL)))

theorem blocks_bound (r d U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (horizon r d U)) :
    Γ ⊢[PRAAx] le (blocks r d U i) d := by
  have pos (a b : PTm n) := Common.pos_of_one_le (span_positive (Γ := Γ) a b)
  exact (succ_monus_succ _ _).eqSymm.eqTrans (Division.quo_lt_of_lt_mul (pos d d)
    (Division.quo_lt_of_lt_mul (pos r d) (Division.quo_lt_of_lt_mul (pos d U) hi)))

#print axioms span_positive
#print axioms span_bound
#print axioms fits_span
#print axioms tag_bound
#print axioms blocks_bound

/-- Decode the whole storage box, including words outside the true list bounds. -/
theorem untag_span (r d U L E J z : PTm n)
    (hE : Γ ⊢[PRAAx] lt E (span r d)) (hJ : Γ ⊢[PRAAx] lt J (span d d))
    (hz : Γ ⊢[PRAAx] lt z (span d U)) :
    let i := tag r d U L E J z
    Γ ⊢[PRAAx] (blocks r d U i ≐ L) ⋏ (labels r d U i ≐ E) ⋏
      (powers r d U i ≐ J) ⋏ (letter d U i ≐ z) := by
  have pos (a b : PTm n) := Common.pos_of_one_le (span_positive (Γ := Γ) a b)
  have out := div_mod_unique_at (pos d U) (.eqRefl (tag r d U L E J z)) hz
  have mid := div_mod_unique_at (pos r d) out.andE₁ hE
  have inn := div_mod_unique_at (pos d d) mid.andE₁ hJ
  exact .andI inn.andE₁ (.andI mid.andE₂ (.andI inn.andE₂ out.andE₂))

theorem untag (r d U L E J z : PTm n) (hL : Γ ⊢[PRAAx] le L d)
    (hE : Γ ⊢[PRAAx] lt E (pw r L)) (hJ : Γ ⊢[PRAAx] lt J (pw d L))
    (hz : Γ ⊢[PRAAx] lt z (span d U)) :
    let i := tag r d U L E J z
    Γ ⊢[PRAAx] (blocks r d U i ≐ L) ⋏ (labels r d U i ≐ E) ⋏
      (powers r d U i ≐ J) ⋏ (letter d U i ≐ z) :=
  untag_span r d U L E J z (fits_span r d L E hL hE) (fits_span d d L J hL hJ) hz

theorem tag_decode (r d U i : PTm n) :
    Γ ⊢[PRAAx] tag r d U (blocks r d U i) (labels r d U i) (powers r d U i) (letter d U i) ≐ i := by
  have split (a b x : PTm n) :=
    (div_mod_at (x := x) (Common.pos_of_one_le (span_positive (Γ := Γ) a b))).andE₁
  have inner := split d d (quo (quo i (span d U)) (span r d))
  have mid := (split r d (quo i (span d U))).eqTrans
    (congrAdd (congrMul (.eqRefl _) inner) (.eqRefl _))
  exact ((split d U i).eqTrans (congrAdd (congrMul (.eqRefl _) mid) (.eqRefl _))).eqSymm

theorem letter_bound (d U i : PTm n) : Γ ⊢[PRAAx] lt (letter d U i) (span d U) :=
  (div_mod_at (Common.pos_of_one_le (span_positive _ _))).andE₂

#print axioms untag_span
#print axioms untag
#print axioms tag_decode
#print axioms letter_bound

end LeanProofs.IPRA.Foundations.PairedWords
