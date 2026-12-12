import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexConstantRows

/-! A cofactor identity on raw polynomials yields a scalar matrix
product in the actual monic algebra. This does not require equality
between codes of rational lists after quotient reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminant (determinant_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalMonicProductRemainder (productDecomposition reduced_product_coefficients)
open GaussianRationalMonicReduction (constant constant_evaluation constant_length)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed embed_canonical)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open TerminalCrossScalar (rows reduced)
open TerminalIndexSplit (raw paired_of_coefficients subst_agrees subst_reducedPair scaleMatrix constant_action represents)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same mul symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equation (T D C W q : PTm n) : Fm PTm n := .all
  (qmul (evaluate (Syn.shift D) (var 0)) (evaluate (Syn.shift C) (var 0)) ≐
    qadd (qmul (evaluate (Syn.shift T) (var 0)) (evaluate (Syn.shift W) (var 0))) (embed (Syn.shift q)))

theorem decompose (T D C W q m : PTm n) (h : Γ ⊢[PRAAx] equation T D C W q) :
    Γ ⊢[PRAAx] productDecomposition T D C W (constant (embed q) m) := by
  unfold productDecomposition
  ipra_enter
  exact h.allOpen.eqTrans (qadd_congr (.eqRefl _)
    ((constant_evaluation _ _ _).eqTrans (recode_eq _ (embed_canonical _))).eqSymm)

theorem cofactor_action (F m A k d C e W w q : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (h : Γ ⊢[PRAAx] equation (polynomial (rows F m) m) (raw A k d) (coefficients C (succ e)) W q) :
    Γ ⊢[PRAAx] same (mul (action (rows F m) (TerminalCrossScalar.scalar F m A k d) m)
      (action (rows F m) (residue F m C e) m) m) (scaleMatrix q m) m := by
  have a : Γ ⊢[PRAAx] represents (rows F m) m (TerminalCrossScalar.scalar F m A k d)
      (raw A k d) (k*d) := reduced F m A k d hm
  have b := representative F m C e hm
  unfold represents at a b
  have t := constant_action (rows F m) (TerminalLocalConstant.constant q m) m q hm (.eqRefl _)
  refine TerminalIndexedMatrix.trans (symm (paired_of_coefficients _ _ _ _ _ hm ?_)) t
  ipra_rw [a,b,constant_rows q m hm] using [subst_agrees,subst_reducedPair]
  exact reduced_product_coefficients _ _ _ _ _ m (k*d) e w hm (monic_length _ _ _) (monic_head _ _ _)
    (determinant_length _ _ _) (coefficients_length _ _) hw (constant_length _ m hm)
    (canonical q m) (decompose _ _ _ _ _ m h)

#print axioms decompose
#print axioms cofactor_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
