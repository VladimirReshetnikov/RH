import IPRADerivations.Foundations.RadixRotation

/-! # Independent rotations in a disjoint union of radix boxes

The quotient by d^f names the box. Its remainder supplies the f
coordinates. Rotating a digit changes only the remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Foundations.RadixRotation

open_ipra
open RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d f i k B j : PTm n}

def rotate (d f i t j : PTm n) :=
  pw d f * quo j (pw d f) + turn d f i t (rem j (pw d f))

def label (d f i j : PTm n) := digit d (rem j (pw d f)) i

ipra_subst rotate [subst_turn,quo,rem]
ipra_subst label [subst_digit,rem]

theorem rotate_parts (f i t j : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] quo (rotate d f i t j) (pw d f) ≐ quo j (pw d f) ⋏
      rem (rotate d f i t j) (pw d f) ≐ turn d f i t (rem j (pw d f)) :=
  div_mod_unique_at (Common.pos_of_one_le (pw_one_le hd f)) (.eqRefl _) (turn_lt _ _ _ _ hd)

theorem rotate_lt (i t : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] lt j (pw d f * B)) :
    Γ ⊢[PRAAx] lt (rotate d f i t j) (pw d f * B) := by
  have h := Common.pos_of_one_le (pw_one_le hd f)
  exact Division.lt_mul_of_quo_lt h (lt_congr (rotate_parts f i t j hd).andE₁.eqSymm
    (.eqRefl _) (Division.quo_lt_of_lt_mul h hj))

theorem rotate_zero (j : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] rotate d f i zero j ≐ j := by
  have h := div_mod_at (x := j) (Common.pos_of_one_le (pw_one_le hd f))
  exact (congrAdd (.eqRefl _) (turn_zero hd hi h.andE₂)).eqTrans h.andE₁.eqSymm

theorem rotate_period (j : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] rotate d f i d j ≐ j := by
  have h := div_mod_at (x := j) (Common.pos_of_one_le (pw_one_le hd f))
  exact (congrAdd (.eqRefl _) (turn_period hd hi h.andE₂)).eqTrans h.andE₁.eqSymm

theorem rotate_succ (t j : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] rotate d f i one (rotate d f i t j) ≐ rotate d f i (succ t) j := by
  have h := rotate_parts f i t j hd
  unfold rotate at h ⊢
  ipra_rw [h.andE₁,h.andE₂] using [subst_turn,quo,rem]
  exact congrAdd (.eqRefl _) (turn_succ t _ hd hi)

theorem rotate_commute (j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i f) (hk : Γ ⊢[PRAAx] lt k f) (ne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] rotate d f i one (rotate d f k one j) ≐ rotate d f k one (rotate d f i one j) := by
  have g := rotate_parts f i one j hd
  have h := rotate_parts f k one j hd
  unfold rotate at g h ⊢
  ipra_rw [h.andE₁,g.andE₁,h.andE₂,g.andE₂] using [subst_turn,quo,rem]
  exact congrAdd (.eqRefl _) (turn_commute _ hd hi hk ne)

theorem label_lt (f i j : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (label d f i j) d :=
  (div_mod_at (x := quo (rem j (pw d f)) (pw d i)) (Common.pos_of_one_le hd)).andE₂

theorem label_rotate (j : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] label d f i (rotate d f i one j) ≐ rem (succ (label d f i j)) d := by
  unfold label
  ipra_rw [(rotate_parts f i one j hd).andE₂] using [subst_digit,rem]
  exact (turn_digit one _ hd hi).eqTrans (congrAp2 remF (succ_eq_add_one _).eqSymm (.eqRefl _))

#print axioms rotate_lt
#print axioms rotate_period
#print axioms rotate_succ
#print axioms rotate_commute
#print axioms label_rotate

end LeanProofs.IPRA.Foundations.RadixRotation
