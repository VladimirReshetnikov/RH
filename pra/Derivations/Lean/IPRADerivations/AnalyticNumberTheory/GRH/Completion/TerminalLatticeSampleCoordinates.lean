import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleScale

/-! Use the same scalar coefficient rows as the corrected element
evaluator. The sample at each label is the Horner value multiplied
by the common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalCrossScalar (rows subst_rows)
open TerminalGeneratorReadback (value)
open TerminalInverseColumn (read)
open TerminalLatticeMixed (coordinates coordinate_at subst_coordinates polynomial subst_polynomial
  conjugateValue moment)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficientBody)
open GaussianRationalHorner (evaluate)
open GaussianPolynomialMonicCompanion (valuesBody)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalTraceGenerator (labels label_at subst_labels)
open TerminalTraceSamples (total term body_at)
open GaussianRationalFiniteSum (sum_multiply)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (B H m D : PTm n) :=
  pairT D (coordinates (multiplier D) (rows H m) m B)
ipra_subst input

theorem embedded_rows (H m : PTm n) :
    Γ ⊢[PRAAx] polynomial (rows H m) m ≐ coefficients H m := by
  apply sequence_congr_bounded
  ipra_enter [hi] using [subst_rows]
  exact (sequence_decode valuesBody hi).eqSymm.eqTrans ((TerminalCrossScalar.read _ _ _ hi).eqTrans
    ((coefficient_lookup _ _ _ hi).eqSymm.eqTrans (sequence_decode coefficientBody hi)))

theorem coordinate (B H m D l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (sndT (input B H m D)) l ≐
      qmul (embed (multiplier D)) (value (read (vector H m) m) m (entry B l)) := by
  refine (entry_congr (snd_pair _ _) (.eqRefl l)).eqTrans ((coordinate_at _ _ _ _ _ hl).eqTrans ?_)
  unfold conjugateValue
  ipra_rw [embedded_rows H m,original_value H m (entry B l)]

theorem sample_term (B H m D i l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] term (entry (labels B (input B H m D) m) l) i ≐
      qmul (embed (multiplier D)) (inst2 TerminalLatticeMixed.body l
        (pairT (pairT B i) (pairT (read (vector H m) m) m))) := by
  have t := label_at B (input B H m D) m l hl
  have a := qmul_congr (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl i) t.fstE)
    (t.sndE.eqTrans (coordinate B H m D l hl))
  refine a.eqTrans (Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (TerminalLatticeMixed.term_at B (read (vector H m) m) m i l).eqSymm))
  exact (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

theorem sample_sum (B H m D i : PTm n) :
    Γ ⊢[PRAAx] total (labels B (input B H m D) m) m i ≐
      qmul (embed (multiplier D)) (moment B (vector H m) m i) := by
  refine Prf.eqTrans ?_ (sum_multiply TerminalLatticeMixed.body _ _ _)
  unfold total
  ipra_qsum_congr [hl]
  ipra_scope l sh Δ shifting [B,H,m,D,i]
  exact (body_at _ _ _).eqTrans (sample_term B' H' m' D' i' l hl)

#print axioms embedded_rows
#print axioms coordinate
#print axioms sample_term
#print axioms sample_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
