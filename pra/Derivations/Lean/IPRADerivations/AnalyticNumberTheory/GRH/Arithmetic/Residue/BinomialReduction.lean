import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.LinearRoots

/-! Binomial reduction using the packet's monic long division.
A positive extra width stores the leading term before reduction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BinomialReduction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The lower word for X^D − c is the constant −c modulo q. -/
theorem relation_lt (q D c : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (rootOf q c) (pw q D) :=
  lt_of_lt_of_le (rem_lt _ q hq) (le_base_pw hD)

private theorem binomial_word (q D N a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] lt D N) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] fullWord q D a ≐ padd q N (xw q D) a := by
  have pos := le_trans Common.one_le_two hq
  refine word_ext pos (full_lt_width hq (lt_of_lt_of_le ha (le_base_pw hD)) hN)
    (padd_lt _ _ _ _ pos) ?_
  simp only [shf_fullWord, shf_padd, shf_zero]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le two (Syn.shift q) := (shift_two_le hq).wk
  exact (cyc_coef (j := var 0) hq' (Order.shift_one_le hD).wk (Order.shift_lt ha).wk).eqTrans
    (padd_coef _ _ _ _ (le_trans Common.one_le_two hq') Prf.hyp0).eqSymm

/-- With D + K available digits, X^D = c + 1 · (X^D − c) is a valid
division with remainder. The computation needs no primality of q. -/
theorem binomial_remainder (q D K c : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] remAt q D K (rootOf q c) (pw q D) K ≐ c := by
  have pos := le_trans Common.one_le_two hq
  have hN : Γ ⊢[PRAAx] lt D (D+K) := lt_congr (add_zero D) (.eqRefl _) (add_lt_left D hK)
  have neg : Γ ⊢[PRAAx] lt (rootOf q c) q := rem_lt _ q pos
  have rel := relation_lt q D c pos hD
  have hX := full_lt_width hq (zero_lt_pw pos D) hN
  have hx : Γ ⊢[PRAAx] xw q D ≐ pw q D := (zero_add _).eqTrans (one_mul _)
  refine rem_eq_of_split q D K _ _ one c hq rel (lt_congr hx (.eqRefl _) hX)
    (lt_of_lt_of_le hq (le_base_pw hK)) (lt_of_lt_of_le hc (le_base_pw hD)) ?_
  have factor := (pmul_one_left q (D+K) _ hq (full_lt_width hq rel hN)).eqTrans
    (binomial_word q D (D+K) _ hq hD hN neg)
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) factor).eqTrans
    ((padd_comm _ _ pos _ _).eqTrans ((padd_assoc _ _ pos _ _ _).eqTrans ?_))
  have cancel := (padd_low_word pos neg hc (le_trans hD (le_add_right D K))).eqTrans (root_add pos hc)
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) cancel).eqTrans
    ((padd_zero_right _ _ pos hX).eqTrans hx)

#print axioms relation_lt
#print axioms binomial_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BinomialReduction
