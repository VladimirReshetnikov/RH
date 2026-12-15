import IPRADerivations.Algebra.FiniteSeries.RationalUniformPower
import IPRADerivations.Algebra.FiniteSeries.EvaluationEntry
import IPRADerivations.Algebra.FiniteSeries.RationalWordTable

/-! # Substitute an integral linear form into a rational series

At a word of degree j only the j-th term contributes. The rational
program multiplies that coefficient by the corresponding entry of
the j-th power and writes exact zeros at all excluded positions.
The clearing exponent comes entirely from the series coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply select subst_select select_one select_zero)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalTupleProduct (fold subst_fold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalLinearBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let N := wordLength (fstT a) (sndT a)
  let j := quo (var 0) (wordBlock (fstT a) (sndT a))
  select (eqb (inst2 wordMask (var 0) a) zero) scalarZero
    (multiply (entry (sndT b) j) (entry (fold (var 1) N j (fstT b)) (var 0)))

def rationalLinearEval (d U Z A : PTm n) :=
  sequence rationalLinearBody (wordLength d U) (pairT (pairT d U) (pairT Z A))
ipra_subst rationalLinearEval [subst_sequence,subst_wordLength]

theorem rational_linear_at (d U Z A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    let j := quo i (wordBlock d U)
    Γ ⊢[PRAAx] entry (rationalLinearEval d U Z A) i ≐
      select (eqb (inst2 wordMask i (pairT d U)) zero) scalarZero
        (multiply (entry A j) (entry (fold (var 1) (wordLength d U) j Z) i)) := by
  intro j
  refine (sequence_decode rationalLinearBody hi).eqTrans ?_
  ipra_rw [word_mask_at d U i] using [subst_select,subst_eqb]
  ipra_eval [rationalLinearBody,subst_select,subst_eqb,subst_inst2,subst_scalarZero,
    subst_multiply,subst_entry,subst_fold,quo,subst_wordBlock,subst_wordLength]

variable [Coefficients] [ModularCoefficients]

theorem scaled_linear_at (p k F R S X d U Z H A B i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hz : Γ ⊢[PRAAx] uniformPrefix p k F R S X zero (wordLength d U) Z H)
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X (succ d) A B)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) (pw p k) F (wordLength d U) H)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d U one H)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d U i (entry (rationalLinearEval d U Z A) i)
      (entry (evalJet (pw p k) F R S d (wordLength d U) H B) i) := by
  let j := quo i (wordBlock d U)
  refine scaled_slot_congr (rational_linear_at _ _ _ _ _ hi) (.eqRefl _) ?_
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d U)) zero) as [ok,miss] with [hp,hq,hF,hR,hz,ha,supp,hom,hi]
  · refine scaled_slot_congr (select_one _ _ _ (eqb_of_eq ok))
      (eval_jet_linear_entry _ _ _ _ _ _ _ _ _ hq hF hR supp hom hi) ?_
    refine .andI ?_ (.impI (.botE _ (Prf.hyp0.impE ok.wk)))
    have a := scaled_prefix_at ha (Common.lt_succ_of_le (word_degree_le d U i hi))
    have b := uniform_prefix_at (uniform_power _ _ _ _ _ _ _ _ _ _ j hp hq hF hR hz) hi
    exact scaled_entry_product hp hq hF hR a b
      ((add_zero j).eqSymm.eqTrans (congrAdd (.eqRefl j) (mul_zero j).eqSymm))
  · refine scaled_slot_zero hp (select_zero _ _ _ (eqb_of_ne miss)) ?_
    exact jet_support_at _ _ _ _ _ _ _ (taylor_at_support _ jetEntry _ _ _ _ _ _ _ _ _
      (word_mask_zero _ _) (word_support_closed _ _) supp) hi miss

theorem scaled_linear_eval (p k F R S X d U Z H A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hz : Γ ⊢[PRAAx] uniformPrefix p k F R S X zero (wordLength d U) Z H)
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X (succ d) A B)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) (pw p k) F (wordLength d U) H)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d U one H) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (rationalLinearEval d U Z A)
      (evalJet (pw p k) F R S d (wordLength d U) H B) := by
  unfold scaledWords
  ipra_enter [hi] with [hp,hq,hF,hR,hz,ha,supp,hom] using [subst_prime,subst_uniformPrefix,
    subst_scaledPrefix,subst_jetSupport,subst_wordHomogeneous,subst_scaledWordAt,subst_entry,
    subst_rationalLinearEval,subst_evalJet,subst_wordLength,pw]
  exact scaled_linear_at _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR hz ha supp hom hi

#print axioms rational_linear_at
#print axioms scaled_linear_at
#print axioms scaled_linear_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
