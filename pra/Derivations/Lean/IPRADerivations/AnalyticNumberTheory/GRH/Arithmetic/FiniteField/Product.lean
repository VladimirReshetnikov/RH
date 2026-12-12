import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimePolynomialInverse
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.EvalTactics

/-! The multiplicative group of the polynomial field.
Canonical residues are the words below p^d. Use a single
working width for the polynomial product and the inverse
descent, so cancellation applies to the same operation. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (monicIrreducibleBit subst_monicIrreducibleBit)
open HeckeColengthMonicWordMultiplication
  (reducedWordProduct reduced_word_product_lt reduced_word_product_assoc)
open HeckeColengthPrimePolynomialInverse (prime_polynomial_inverse_correct reduced_word_product_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valid (p d H : PTm n) :=
  le one (ap1 primeCode p) ⋏ le one d ⋏ lt H (pw p d) ⋏ monicIrreducibleBit p d H ≐ one

def member (p d a : PTm n) := lt a (pw p d) ⋏ neg (a ≐ zero)

def width (d : PTm n) := d+succ d+d

def mul (p d H a b : PTm n) := reducedWordProduct p (width d) d H a b

ipra_subst valid [subst_ap1,subst_monicIrreducibleBit]
ipra_subst member
ipra_subst width
theorem subst_mul {r : ℕ} (σ : Fin n → PTm r) (p d H a b : PTm n) :
    Syn.subst σ (mul p d H a b) =
      mul (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [mul,reducedWordProduct,subst_rmod,pmul,subst_four,subst_width]

variable {p d H a b c : PTm n}

theorem base (h : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] le two p :=
  (prime_of_test h.andE₁).andE₁

theorem pos (h : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] le one p :=
  le_trans Common.one_le_two (base h)

theorem wide (d : PTm n) : Γ ⊢[PRAAx] le (d+d+d) (width d) := by ipra_le! using [width]
theorem fits (d : PTm n) : Γ ⊢[PRAAx] le d (width d) := by ipra_le! using [width]

theorem identity (h : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] member p d one :=
  .andI (lt_of_lt_of_le (base h) (le_base_pw h.andE₂.andE₁)) (.impI (succ_ne_zero' _ .hyp0))

theorem bound (h : Γ ⊢[PRAAx] valid p d H) (a b : PTm n) :
    Γ ⊢[PRAAx] lt (mul p d H a b) (pw p d) :=
  reduced_word_product_lt _ _ _ _ _ _ (base h) h.andE₂.andE₂.andE₁ (fits d)

theorem comm (h : Γ ⊢[PRAAx] valid p d H) (a b : PTm n) :
    Γ ⊢[PRAAx] mul p d H a b ≐ mul p d H b a :=
  rmod_congr_arg (pmul_comm _ _ _ _ (pos h))

theorem assoc (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hc : Γ ⊢[PRAAx] lt c (pw p d)) :
    Γ ⊢[PRAAx] mul p d H (mul p d H a b) c ≐ mul p d H a (mul p d H b c) :=
  reduced_word_product_assoc _ _ _ _ _ _ _ (base h) h.andE₂.andE₂.andE₁ (wide d) ha hb hc

theorem left_one (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] mul p d H one a ≐ a :=
  (rmod_congr_arg (pmul_one_left p _ a (base h) (lt_of_lt_of_le ha
    (pw_le_pw_exp (pos h) (fits d))))).eqTrans (rmod_low (base h) h.andE₂.andE₂.andE₁ (fits d) ha)

theorem right_one (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] mul p d H a one ≐ a := (comm h _ _).eqTrans (left_one h ha)

theorem right_zero (h : Γ ⊢[PRAAx] valid p d H) (a : PTm n) :
    Γ ⊢[PRAAx] mul p d H a zero ≐ zero :=
  (comm h _ _).eqTrans ((rmod_congr_arg (pmul_zero_left p _ a (pos h))).eqTrans
    (rmod_low (base h) h.andE₂.andE₂.andE₁ (fits d) (zero_lt_pw (pos h) d)))

theorem cancel (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (hc : Γ ⊢[PRAAx] lt c (pw p d))
    (e : Γ ⊢[PRAAx] mul p d H a b ≐ mul p d H a c) : Γ ⊢[PRAAx] b ≐ c := by
  have u := prime_polynomial_inverse_correct p (width d) d H a (base h) h.andE₁ h.andE₂.andE₁
    (le_refl _) h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ ha.andE₁ ha.andE₂
  exact reduced_word_product_cancel _ _ _ _ _ _ _ _ (base h) h.andE₂.andE₂.andE₁ (wide d)
    ha.andE₁ u.andE₁ hb hc u.andE₂ e

theorem closed (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] member p d a) (hb : Γ ⊢[PRAAx] member p d b) :
    Γ ⊢[PRAAx] member p d (mul p d H a b) := by
  refine .andI (bound h _ _) (.impI (hb.andE₂.wk.impE ?_))
  exact cancel h.wk ha.wk hb.andE₁.wk (zero_lt_pw (pos h.wk) d) (Prf.hyp0.eqTrans (right_zero h.wk a).eqSymm)

#print axioms assoc
#print axioms cancel
#print axioms closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
