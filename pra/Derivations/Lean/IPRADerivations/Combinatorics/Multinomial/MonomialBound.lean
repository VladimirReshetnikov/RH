import IPRADerivations.Combinatorics.BinomialTwo
import IPRADerivations.Combinatorics.FactorialMajorization
import IPRADerivations.Combinatorics.Multinomial.Basic

/-! # A single term of a multinomial expansion

After clearing factorials, the comparison holds even when a partial
sum of the bases vanishes. A prefix step uses just the corresponding
term of a binomial expansion and the factorial splitting identity. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Combinatorics.Multinomial.MonomialBound

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open Binomial (binom)
open BinomialTwo (bt bt_at binomial_two)
open FactorialMajorization (factorials)
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)
open Vandermonde (gb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem binomial_term (X Y k l : PTm n) :
    Γ ⊢[PRAAx] le (binom (k+l) k * pw X k * pw Y l) (pw (X+Y) (k+l)) := by
  have hk : Γ ⊢[PRAAx] le k (k+l) := le_add_right _ _
  have coeff : Γ ⊢[PRAAx] gb (k+l) k ≐ binom (k+l) k :=
    (congrMul (Stirling.gle_of_le hk) (.eqRefl _)).eqTrans (one_mul _)
  have term := term_le_sum bt (x := pairT (k+l) (pairT X Y)) (Order.lt_succ_of_le hk)
  exact le_congr ((bt_at _ _ _ _).eqTrans (congrMul (congrMul coeff (.eqRefl _))
    (congrAp2 powF (add_monus' l k) (.eqRefl Y)))) (binomial_two _ _ _) term

private theorem append (P F X Y k l : PTm n) (old : Γ ⊢[PRAAx] le (P*fact k) (F*pw X k)) :
    Γ ⊢[PRAAx] le (P*pw Y l*fact (k+l)) (F*fact l*pw (X+Y) (k+l)) := by
  have first := mul_le_mul_right (fact l * binom (k+l) k * pw Y l) old
  have last := mul_le_mul_left (F*fact l) (binomial_term (Γ := Γ) X Y k l)
  ipra_rw [split_factorial k l]
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring) first) last

theorem pair (X Y k l : PTm n) :
    Γ ⊢[PRAAx] le (fact (k+l)*pw X k*pw Y l) (fact k*fact l*pw (X+Y) (k+l)) := by
  ipra_rw [split_factorial k l]
  exact le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (fact k*fact l) (binomial_term X Y k l))

def powers (f d : PTm 2) : PTm 2 := pw f d
def mixed (f d : PTm 2) := powers (fstB f) (sndB d)

theorem powers_at (f d : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers f d) i x ≐ pw (inst2 f i x) (inst2 d i x) := by
  simp only [powers,inst2,pw,subst_ap2]
  exact .eqRefl _

theorem mixed_at (f d : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (mixed f d) i (pairT x y) ≐ pw (inst2 f i x) (inst2 d i y) := by
  refine (powers_at _ _ _ _).eqTrans ?_
  rw [inst2_fstB,inst2_sndB]
  ipra_rw [fst_pair,snd_pair]

theorem factorials_at (d : PTm 2) (i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (factorials d) i y ≐ fact (inst2 d i y) := by
  simp only [factorials,inst2,fact,subst_ap2,PTm.subst_zero]
  exact .eqRefl _

/-- The bases and exponents can be read from independent parameters. -/
theorem finite_mixed (f d : PTm 2) (N x y : PTm n) :
    let D := ap2 (sumF d) N y
    let S := ap2 (sumF f) N x
    Γ ⊢[PRAAx] le (ap2 (prodF (mixed f d)) N (pairT x y)*fact D)
      (ap2 (prodF (factorials d)) N y*pw S D) := by
  dsimp only
  ipra_induct_upto N using [fact]
  · ipra_rw* [prod_zero,sum_zero,fact_zero,pw_zero] using [fact]
    exact le_refl _
  · ipra_step [ih,_hi] using [fact]
    ipra_rw* [prod_succ',sum_succ',mixed_at,factorials_at] using [fact]
    exact append _ _ _ _ _ _ ih

/-- Substitute a known total degree and an upper bound for the product
of the exponent factorials. -/
theorem of_factorial_le (f d : PTm 2) (N x y : PTm n) {D F : PTm n}
    (degree : Γ ⊢[PRAAx] ap2 (sumF d) N y ≐ D)
    (cap : Γ ⊢[PRAAx] le (ap2 (prodF (factorials d)) N y) F) :
    Γ ⊢[PRAAx] le (fact D * ap2 (prodF (mixed f d)) N (pairT x y))
      (F * pw (ap2 (sumF f) N x) D) := by
  refine le_congr ?_ (congrMul (.eqRefl _) (congrAp2 powF degree (.eqRefl _)))
    (le_trans (finite_mixed f d N x y) (mul_le_mul_right _ cap))
  exact (mul_comm _ _).eqTrans (congrMul (congrAp2 factF degree (.eqRefl _)) (.eqRefl _))

/-- The product of powers is one cleared multinomial term of
`(∑ fᵢ)^(∑ dᵢ)`, including zero rows and the empty product. -/
theorem finite (f d : PTm 2) (N x : PTm n) :
    let D := ap2 (sumF d) N x
    let S := ap2 (sumF f) N x
    Γ ⊢[PRAAx] le (ap2 (prodF (powers f d)) N x*fact D)
      (ap2 (prodF (factorials d)) N x*pw S D) := by
  refine le_congr (congrMul ?_ (.eqRefl _)) (.eqRefl _) (finite_mixed f d N x x)
  ipra_prod_congr [_hi]
  exact (mixed_at _ _ _ _ _).eqTrans (powers_at _ _ _ _).eqSymm

#print axioms binomial_term
#print axioms append
#print axioms pair
#print axioms powers_at
#print axioms mixed_at
#print axioms factorials_at
#print axioms finite_mixed
#print axioms of_factorial_le
#print axioms finite

end LeanProofs.IPRA.Combinatorics.Multinomial.MonomialBound
