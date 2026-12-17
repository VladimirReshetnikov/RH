import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Foundations.KroneckerDegrees
import IPRADerivations.Foundations.PowerDigit
import IPRADerivations.Foundations.RadixInsert
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! # Evaluate a Kronecker monomial on arbitrary Gaussian inputs

Read the first N digits of the exponent as multiplicities. When the
sum of the two total degrees is below the radix, evaluating the sum of
the exponent words gives the product of the two evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit power_digit)
open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum)
open GaussianRationalHorner (canonical qmul subst_qmul)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ product_canonical
  raw_one_left product_split product_index_congr offset_at)
open GaussianRationalProductAlgebra (oneTerms product_one_of_terms)
open GaussianRationalPowerAlgebra (power_add qmul_shuffle)
open GaussianRationalReciprocal (power powerF power_zero power_succ subst_power)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def variablePower (w b e i : PTm n) := power (entry w i) (dg b i e)
ipra_subst variablePower [dg,pw,subst_ap2]

def digitBody : PTm 2 :=
  variablePower (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def monomial (w b N e : PTm n) := qprod digitBody N (pairT w (pairT b e))
ipra_subst monomial

theorem digit_at (w b e i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody i (pairT w (pairT b e)) ≐ variablePower w b e i := by
  ipra_eval [digitBody,subst_variablePower]

theorem monomial_canonical (w b N e : PTm n) :
    Γ ⊢[PRAAx] canonical (monomial w b N e) := product_canonical _ _ _

theorem monomial_congr {w b N e f : PTm n} (h : Γ ⊢[PRAAx] e ≐ f) :
    Γ ⊢[PRAAx] monomial w b N e ≐ monomial w b N f := by
  ipra_rw [h] using [subst_monomial]

theorem paired_product (A B C : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐
        qmul (inst2 B (var 0) (Syn.shift y)) (inst2 C (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] qprod A N x ≐ qmul (qprod B N y) (qprod C N z) := by
  ipra_induct_upto N using [subst_qprod,subst_qmul]
  · ipra_rw [product_zero,product_zero,product_zero] using [subst_qmul]
    exact (qmul_one_right _ qone_canonical).eqSymm
  · ipra_step [ih,hi] using [subst_qprod,subst_qmul]
    refine (product_succ _ _ _).eqTrans ((qmul_congr ih (h.allOpen.wk.wk.impE hi)).eqTrans ?_)
    exact (qmul_shuffle _ _ _ _).eqTrans (qmul_congr (product_succ _ _ _).eqSymm
      (product_succ _ _ _).eqSymm)

def noCarry (b N e f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ digit (Syn.shift b) (Syn.shift e+Syn.shift f) (var 0) ≐
    digit (Syn.shift b) (Syn.shift e) (var 0) + digit (Syn.shift b) (Syn.shift f) (var 0))

ipra_subst noCarry [Syn.subst_shift,Syn.shift_subst,subst_digit]

theorem monomial_add_of_digits (w b N e f : PTm n) (h : Γ ⊢[PRAAx] noCarry b N e f) :
    Γ ⊢[PRAAx] monomial w b N (e+f) ≐ qmul (monomial w b N e) (monomial w b N f) := by
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  refine (digit_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (qmul_congr (digit_at _ _ _ _) (digit_at _ _ _ _)).eqSymm)
  exact (congrAp2 powerF (h.allOpen.wk.impE hi) (.eqRefl _)).eqTrans (power_add _ _ _)

theorem monomial_product (w T N A B : PTm n)
    (bound : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) T) :
    let e := substitutedExponent A (succ T) N
    let f := substitutedExponent B (succ T) N
    Γ ⊢[PRAAx] monomial w (succ T) N (e+f) ≐
      qmul (monomial w (succ T) N e) (monomial w (succ T) N f) := by
  intro e f
  refine monomial_add_of_digits _ _ _ _ _ ?_
  dsimp only [e,f]
  ipra_enter [hi] with [bound] using [noCarry,subst_digit,totalDegree,substitutedExponent,subst_ap2]
  exact digit_of_exponent_sum _ _ _ _ _ bound hi

theorem product_of_addresses (w T N A B e f : PTm n)
    (he : Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ e)
    (hf : Γ ⊢[PRAAx] substitutedExponent B (succ T) N ≐ f)
    (bound : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) T) :
    Γ ⊢[PRAAx] monomial w (succ T) N (e+f) ≐
      qmul (monomial w (succ T) N e) (monomial w (succ T) N f) :=
  (monomial_congr (congrAdd he hf).eqSymm).eqTrans ((monomial_product _ _ _ _ _ bound).eqTrans
    (qmul_congr (monomial_congr he) (monomial_congr hf)))

variable {N T e f k l : PTm n}

theorem no_carry (he : Γ ⊢[PRAAx] word T N e k) (hf : Γ ⊢[PRAAx] word T N f l)
    (room : Γ ⊢[PRAAx] le (k+l) T) : Γ ⊢[PRAAx] noCarry (succ T) N e f := by
  ipra_enter [hi] with [he,hf,room] using [noCarry,subst_word,subst_digit]
  have bound := le_congr (congrAdd he.andE₂ hf.andE₂).eqSymm (.eqRefl _) room
  ipra_rw [he.andE₁.eqSymm,hf.andE₁.eqSymm] using [subst_digit]
  exact digit_of_exponent_sum _ _ _ _ _ bound hi

theorem monomial_add (X : PTm n) (he : Γ ⊢[PRAAx] word T N e k) (hf : Γ ⊢[PRAAx] word T N f l)
    (room : Γ ⊢[PRAAx] le (k+l) T) :
    Γ ⊢[PRAAx] monomial X (succ T) N (e+f) ≐ qmul (monomial X (succ T) N e) (monomial X (succ T) N f) :=
  monomial_add_of_digits X _ _ _ _ (no_carry he hf room)

theorem monomial_zero (w b N : PTm n) :
    Γ ⊢[PRAAx] monomial w b N zero ≐ qone := by
  refine product_one_of_terms _ _ _ ?_
  ipra_enter [_hi] using [oneTerms,subst_inst2]
  exact (digit_at _ _ _ _).eqTrans
    ((congrAp2 powerF (digit_zero _ _) (.eqRefl _)).eqTrans (power_zero _))

theorem inactive (w b i a : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (ne : Γ ⊢[PRAAx] neg (i ≐ a)) :
    Γ ⊢[PRAAx] inst2 digitBody i (pairT w (pairT b (pw b a))) ≐ qone :=
  (digit_at _ _ _ _).eqTrans ((congrAp2 _ ((power_digit b a i hb).eqTrans
    (eqb_of_ne ne)) (.eqRefl _)).eqTrans (power_zero _))

theorem active (w b a : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] inst2 digitBody a (pairT w (pairT b (pw b a))) ≐ recode (entry w a) :=
  (digit_at _ _ _ _).eqTrans ((congrAp2 _ ((power_digit b a a hb).eqTrans
    (eqb_of_eq (.eqRefl _))) (.eqRefl _)).eqTrans ((power_succ _ zero).eqTrans
      ((qmul_congr (power_zero _) (.eqRefl _)).eqTrans (raw_one_left _))))

theorem inactive_prefix (w b a : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] monomial w b a (pw b a) ≐ qone := by
  apply product_one_of_terms
  unfold oneTerms
  ipra_enter [hi] with [hb] using [subst_pairT]
  exact inactive _ _ _ _ hb (Common.ne_of_lt hi)

theorem monomial_at (w b a N : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] monomial w b N (pw b a) ≐ recode (entry w a) := by
  let x := pairT w (pairT b (pw b a))
  have upto := (product_succ (Γ := Γ) digitBody a x).eqTrans
    ((qmul_congr (inactive_prefix w b a hb) (active w b a hb)).eqTrans
      ((qmul_recode_right _ _).eqTrans (raw_one_left _)))
  refine (product_index_congr digitBody (eq_add_of_le ha) (.eqRefl x)).eqTrans
    ((product_split _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((qmul_one_right _ (product_canonical _ _ _)).eqTrans upto)
  refine qmul_congr (.eqRefl _) (product_one_of_terms _ _ _ ?_)
  unfold oneTerms
  dsimp only [x]
  ipra_enter [_hi] with [hb] using [subst_pairT]
  refine (offset_at _ _ _ _).eqTrans (inactive _ _ _ _ hb (.impI ?_))
  exact lt_irrefl _ _ (le_congr (.eqRefl _) Prf.hyp0 (le_add_right _ _))

#print axioms monomial_zero
#print axioms monomial_at
#print axioms monomial_add
#print axioms product_of_addresses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
