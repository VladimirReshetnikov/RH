import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorRelation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! Evaluate the literal monic input used for the Gram solver.
Its leading one contributes the missing power of the generator.
Consequently the recovered trace estimate is a residual bound for
this very input, with its original width-one rational rows. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMonic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianPolynomialMonicCompanion (monic_head monic_tail monic_length values_lookup)
open GaussianRationalHorner (evaluate horner hornerF horner_zero horner_succ qadd qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power power_canonical power_zero power_succ bound_congr)
open GaussianRationalRowElimination (distribute_right)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qadd_commutative)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open TerminalCrossScalar (rows)
open TerminalGeneratorReadback (value)
open TerminalGeneratorRelation (cost near)
open TerminalGeneratorSide (generator)
open TerminalTraceGenerator (relation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (P m : PTm n) := polynomial (rows P m) m
def law (P m z j : PTm n) := horner (input P m) z (succ j) ≐
  qadd (horner (coefficients P m) z j) (power z j)

ipra_subst input
ipra_subst law

theorem tail (P m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (input P m) (succ j) ≐ entry (coefficients P m) j :=
  (monic_tail _ _ _ _ hj).eqTrans ((values_lookup _ _ _ _ hj).eqSymm.eqTrans
    ((TerminalCrossScalar.read P m j hj).eqTrans (coefficient_lookup _ _ _ hj).eqSymm))

theorem step (P m z j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (ih : Γ ⊢[PRAAx] law P m z j) :
    Γ ⊢[PRAAx] law P m z (succ j) := by
  refine (horner_succ _ _ _).eqTrans ?_
  refine (qadd_congr ((qmul_congr ih (.eqRefl _)).eqTrans (distribute_right _ _ _))
    (tail P m j hj)).eqTrans ?_
  refine (qadd_associative _ _ _).eqTrans
    ((qadd_congr (.eqRefl _) (qadd_commutative _ _)).eqTrans ?_)
  exact (qadd_associative _ _ _).eqSymm.eqTrans
    (qadd_congr (horner_succ _ _ _).eqSymm (power_succ _ _).eqSymm)

theorem evaluation (P m z : PTm n) : Γ ⊢[PRAAx]
    evaluate (input P m) z ≐ qadd (value P m z) (power z m) := by
  have all (k : PTm n) (hk : Γ ⊢[PRAAx] le k m) : Γ ⊢[PRAAx] law P m z k := by
    ipra_induct_upto k using [subst_law]
    · unfold law
      exact (horner_succ _ _ _).eqTrans
        (qadd_congr ((qmul_congr (horner_zero _ _) (.eqRefl _)).eqTrans
          ((GaussianRationalSyntheticDivision.qmul_zero_left _).eqTrans (horner_zero _ _).eqSymm))
          ((monic_head _ _ _).eqTrans (power_zero _).eqSymm))
    · ipra_step [ih,hj] with [hk] using [subst_law]
      exact step _ _ _ _ (le_trans hj hk) ih
  exact (congrAp3 hornerF (monic_length _ _ _) (.eqRefl (input P m)) (.eqRefl z)).eqTrans
    ((all m (le_refl m)).eqTrans (qadd_congr (congrAp3 hornerF (coefficients_length P m).eqSymm
      (.eqRefl (coefficients P m)) (.eqRefl z)) (.eqRefl _)))

theorem residual (A m H Q D R i : PTm n) (h : Γ ⊢[PRAAx] generator A m H Q D R)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
      bounded (evaluate (input (relation A m) m) (entry A i)) (cost m H Q) D := by
  have t := (evaluation (Γ := Γ) (relation A m) m (entry A i)).eqTrans
    (qadd_congr (.eqRefl _) (negative_involution _ (power_canonical _ _)).eqSymm)
  exact bound_congr t.eqSymm (.eqRefl _) (.eqRefl _) (near _ _ _ _ _ _ _ h hi)

#print axioms evaluation
#print axioms residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMonic
