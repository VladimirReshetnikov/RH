import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNaturalCancellation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialTransform
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonNormalized
import IPRADerivations.Combinatorics.NewtonBernoulliReflection

/-! # The ordinary binomial transform of the normalized Newton sequence

The contribution of degree zero is constant in the residue a.
Start the partial sum with this term, then clear the same positive
denominator in every remaining summand. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli
  (beta_zero shiftSum subst_shiftSum shiftSum_zero shiftSum_succ shiftWeight shiftWeight_zero shift)
open LeanProofs.IPRA.Analysis
open Products (fact)
open RationalArithmetic (add multiply add_guard subst_add subst_multiply)
open RationalAlgebra (multiply_add multiply_congr add_associative add_congr)
open RationalBinomial (termBody term_at transform)
open RationalIntegerNormalization (integerCode subst_integerCode integerCode_congr normalize
  subst_normalize)
open RationalNormalForm (normalize_well_formed)
open RationalSignedInteger (code_add natCode subst_natCode)
open RationalNaturalFractions (clear_normalize cancel_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m i j : PTm n}

def bias (N m : PTm n) :=
  normalize (-(ZT.ofNat (fact (succ (succ m))))) (denominator N m)
ipra_subst bias [subst_normalize,ZT.subst_neg,ZT.subst_ofNat,fact,subst_denominator]

def family : PTm 2 := value (fstT (var 1)) (var 0) (sndT (var 1))

theorem family_at (N i a : PTm n) :
    Γ ⊢[PRAAx] inst2 family i (pairT N a) ≐ value N i a := by
  ipra_eval! [family,subst_value]

def partialSum (N m a j : PTm n) :=
  add (bias N m) (RationalFiniteSum.sum (termBody family) j (pairT m (pairT N a)))
ipra_subst partialSum [subst_add,subst_bias,RationalFiniteSum.subst_sum,subst_pairT]

private theorem initial (m a : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (partialSum N m a zero) ≐
      integerCode (-(shiftSum N (succ m) a one)) := by
  have hd := denominator_pos m hn
  refine ipra_chain [
    multiply_congr (.eqRefl _) (add_congr (.eqRefl _) (RationalGaussianRealPart.rational_sum_zero _ _)),
    multiply_congr (.eqRefl _) (RationalSumZero.add_zero_right _ (normalize_well_formed _ _ hd)),
    clear_normalize _ hd, integerCode_congr ?_]
  ipra_lc ZT.toZ_eq (shiftSum_succ (Γ := Γ) N (succ m) a zero) +
    ZT.toZ_eq (shiftSum_zero (Γ := Γ) N (succ m) a) +
    𝔞 (shiftWeight (succ m) zero) * ZT.toZ_eq (beta_zero (Γ := Γ) N a) +
    natEq (shiftWeight_zero (Γ := Γ) (succ m))

private theorem next (a : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le i m)
    (ih : Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (partialSum N m a i) ≐
      integerCode (-(shiftSum N (succ m) a (succ i)))) :
    Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (partialSum N m a (succ i)) ≐
      integerCode (-(shiftSum N (succ m) a (succ (succ i)))) := by
  have at_i := (term_at (Γ := Γ) family m (pairT N a) i).eqTrans
    (multiply_congr (.eqRefl _) (family_at N i a))
  refine ipra_chain [
    multiply_congr (.eqRefl _) (add_congr (.eqRefl _)
      (RationalFiniteSum.sum_succ (termBody family) i (pairT m (pairT N a)))),
    multiply_congr (.eqRefl _) (add_associative _ _ _).eqSymm,
    multiply_add _ _ _,
    add_congr ih ((multiply_congr (.eqRefl _) at_i).eqTrans (clear_term a hn hi)),
    code_add _ _, integerCode_congr ?_]
  ipra_zlc shiftSum_succ (Γ := Γ) N (succ m) a (succ i)

theorem clear_partial (a : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] le j (succ m)) :
    Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (partialSum N m a j) ≐
      integerCode (-(shiftSum N (succ m) a (succ j))) := by
  ipra_induct_upto j using [subst_multiply,subst_natCode,subst_denominator,subst_partialSum,
    subst_integerCode,ZT.subst_neg,subst_shiftSum]
  · exact initial m a hn
  ipra_step [ih,hr] with [hn,hj] using [subst_multiply,subst_natCode,subst_denominator,
    subst_partialSum,subst_integerCode,ZT.subst_neg,subst_shiftSum]
  exact next _ hn (Order.le_of_lt_succ (lt_of_lt_of_le hr hj)) ih

theorem value_succ (m a : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] value N m (succ a) ≐ add (bias N m) (transform family m (pairT N a)) := by
  refine cancel_natCode (denominator_pos m hn) (value_guard _ _ hn) (add_guard _ _) ?_
  refine ipra_chain [clear _ _ hn, integerCode_congr ?_,
    ← clear_partial a hn (le_refl (succ m))]
  ipra_zlc -(shift (Γ := Γ) N (succ m) a)

#print axioms family_at
#print axioms clear_partial
#print axioms value_succ

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
