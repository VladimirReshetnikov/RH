import IPRADerivations.Algebra.FiniteSeries.RationalRootWords
import IPRADerivations.Algebra.FiniteSeries.RationalTrace
import IPRADerivations.Algebra.FiniteSeries.MatrixRescale
import IPRADerivations.Algebra.FiniteSeries.RescaleDilation

/-! # Normalized traces as packed rational series

A pointwise residue comparison alone cannot certify exact zeros off
the word support. Mask the rational table before taking products. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def traceWordBody : PTm 2 :=
  select (eqb (inst2 wordMask (var 0) (fstT (var 1))) zero) scalarZero
    (rationalTrace (entry (sndT (sndT (var 1))) (var 0)) (fstT (sndT (var 1))))

def maskedTraceTable (t d L B : PTm n) :=
  sequence traceWordBody (wordLength d L) (pairT (pairT d L) (pairT t B))
ipra_subst maskedTraceTable [subst_sequence,subst_wordLength]

theorem masked_trace_at (t d L B i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (maskedTraceTable t d L B) i ≐
      select (eqb (inst2 wordMask i (pairT d L)) zero) scalarZero (rationalTrace (entry B i) t) := by
  refine (sequence_decode traceWordBody hi).eqTrans ?_
  ipra_rw [word_mask_at] using [subst_inst2,subst_select,subst_eqb]
  ipra_eval [traceWordBody,subst_select,subst_eqb,subst_inst2,subst_scalarZero,subst_rationalTrace,subst_entry]

variable [Coefficients]

theorem matrix_product_support (q F R S d L m M A : PTm n) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L)
      (matrixProduct q F R S d L m M A) :=
  form_product_support _ _ _ _ _ _ _ _ _ _ (matrix_body_forms _ _ _ _ _ _ _ _)

theorem scaled_masked_word [ModularCoefficients] {p k F R S X d L A i x y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (support : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (h : Γ ⊢[PRAAx] scaledEntry p k F R S X (quo i (wordBlock d L))
      x (entry A i))
    (read : Γ ⊢[PRAAx] y ≐ select (eqb (inst2 wordMask i (pairT d L)) zero) scalarZero x) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d L i y (entry A i) := by
  refine scaled_slot_congr read (.eqRefl _) ?_
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d L)) zero) as [ok,miss] with [hp,hi,support,h]
  · exact scaled_slot_congr (select_one _ _ _ (eqb_of_eq ok)) (.eqRefl _)
      (.andI h (.impI (.botE _ (Prf.hyp0.impE ok.wk))))
  · exact scaled_slot_zero hp (select_zero _ _ _ (eqb_of_ne miss))
      (jet_support_at _ _ _ _ _ _ _ support hi miss)

theorem scaled_trace_word [ModularCoefficients] {p k F R S X t d L B A i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (support : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (h : Γ ⊢[PRAAx] scaledEntry p k F R S X (quo i (wordBlock d L))
      (rationalTrace (entry B i) t) (entry A i)) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d L i (entry (maskedTraceTable t d L B) i) (entry A i) :=
  scaled_masked_word hp hi support h (masked_trace_at _ _ _ _ _ hi)

#print axioms scaled_masked_word
#print axioms masked_trace_at
#print axioms matrix_product_support
#print axioms scaled_trace_word

end LeanProofs.IPRA.Algebra.FiniteSeries
