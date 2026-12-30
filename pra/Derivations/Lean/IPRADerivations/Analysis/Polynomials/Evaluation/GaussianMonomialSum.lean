import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalRightPadding
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianLocalPolynomialFold
import IPRADerivations.Core.EvalTactics

/-! # A dense coefficient list for a sum of monomials

The width depends only on the degree budget. The exponent is clipped
to that budget so that a term with a zero coefficient can carry an
arbitrary exponent without affecting either width or evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonomialSum

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialFold
  (fold fold_length fold_evaluation sumValues valueBody value_row_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalMonicReduction (constant constant_length constant_evaluation)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalRightPadding (pad pad_length evaluate_pad)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalTranslation (evaluate_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monomial (D c e : PTm n) :=
  let t := monus D e
  pad (constant c (succ t)) (monus D t)
ipra_subst monomial

theorem monomial_length (D c e : PTm n) :
    Γ ⊢[PRAAx] length (monomial D c e) ≐ succ D :=
  (pad_length _ _).eqTrans ((congrAdd (constant_length c _ (Common.one_le_succ _)) (.eqRefl _)).eqTrans
    ((succ_add _ _).eqTrans (congrSucc (eq_add_of_le (Common.monus_le_self D e)).eqSymm)))

theorem monomial_evaluation (D c e z : PTm n) :
    Γ ⊢[PRAAx] evaluate (monomial D c e) z ≐ qmul c (power z (monus D (monus D e))) :=
  (evaluate_pad _ z _).eqTrans
    ((qmul_congr (constant_evaluation c _ z) (.eqRefl _)).eqTrans (qmul_recode_left _ _))

private def rowBody (f g : PTm 2) : PTm 2 :=
  monomial (fstT (var 1)) (inst2 f (var 0) (sndT (var 1))) (inst2 g (var 0) (sndT (var 1)))

def rows (f g : PTm 2) (D N x : PTm n) := sequence (rowBody f g) N (pairT D x)

def polynomial (f g : PTm 2) (D N x : PTm n) := fold (rows f g D N x) (succ D) N

ipra_subst rows
ipra_subst polynomial

theorem row_at (f g : PTm 2) (D N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rows f g D N x) i ≐ monomial D (inst2 f i x) (inst2 g i x) := by
  refine (sequence_decode (rowBody f g) hi).eqTrans ?_
  ipra_eval! [rowBody,subst_monomial,subst_inst2]

theorem polynomial_length (f g : PTm 2) (D N x : PTm n) :
    Γ ⊢[PRAAx] length (polynomial f g D N x) ≐ succ D := fold_length _ _ _

theorem polynomial_evaluation (f g : PTm 2) (D N x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial f g D N x) z ≐ sumValues (rows f g D N x) N z := by
  refine fold_evaluation _ _ _ _ ?_
  ipra_enter [hi] using [Syn.shift,PTm.subst_succ,subst_rows]
  exact (congrFst (row_at f g _ _ _ (var 0) hi)).eqTrans (monomial_length _ _ _)

theorem value_at (f g : PTm 2) (D N x z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 valueBody i (pairT (rows f g D N x) z) ≐
      qmul (inst2 f i x) (power z (monus D (monus D (inst2 g i x)))) :=
  (value_row_at _ _ _).eqTrans ((evaluate_congr (row_at f g D N x i hi) (.eqRefl _)).eqTrans
    (monomial_evaluation _ _ _ _))

theorem value_bounded (f g : PTm 2) (D N x z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (he : Γ ⊢[PRAAx] le (inst2 g i x) D) :
    Γ ⊢[PRAAx] inst2 valueBody i (pairT (rows f g D N x) z) ≐
      qmul (inst2 f i x) (power z (inst2 g i x)) :=
  (value_at f g D N x z i hi).eqTrans
    (qmul_congr (.eqRefl _) (congrAp2 powerF (Common.monus_monus_of_le he) (.eqRefl z)))

theorem value_zero (f g : PTm 2) (D N x z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hc : Γ ⊢[PRAAx] inst2 f i x ≐ qzero) :
    Γ ⊢[PRAAx] inst2 valueBody i (pairT (rows f g D N x) z) ≐ qzero :=
  (value_at f g D N x z i hi).eqTrans ((qmul_congr hc (.eqRefl _)).eqTrans (qmul_zero_left _))

#print axioms monomial_length
#print axioms monomial_evaluation
#print axioms row_at
#print axioms polynomial_length
#print axioms polynomial_evaluation
#print axioms value_at
#print axioms value_bounded
#print axioms value_zero

end LeanProofs.IPRA.Analysis.GaussianMonomialSum
