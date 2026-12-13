import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEulerRank

/-! Reversal and negation send the original descending monic
polynomial to the ascending companion tested by the trace theorem.
The discrepancy is exactly the monic value, for every sample. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bound_congr)
open TerminalLatticeMixed (scalarRead rootTests coefficientPacket)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalEulerQuotient (original subst_original)
open RationalGaussianEmbedding (embed embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell one_mul_canonical)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalHorner (evaluate horner hornerF horner_zero horner_succ qadd qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianInverseBinomialRows (negative_congr)
open RationalAlgebra (negative_congr)
open RationalGaussianEmbedding (embed_negative embed_multiply embed_one embed_canonical)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open TerminalInverseColumn (read read_at subst_read)
open TerminalGeneratorReadback (value)

def flipped (F m : PTm n) := read (rows (ascending F m) m) m
ipra_subst flipped [subst_read,subst_rows,subst_ascending]

theorem singleton (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (rows F m) i zero ≐ entry F i :=
  (entry_congr (row_at F m i hi) (.eqRefl zero)).eqTrans (singleton_lookup _)

theorem negated (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (entry (ascending F m) i) ≐ qnegative (embed (entry F (slot m i))) :=
  (embed_congr (ascending_at F m i hi)).eqTrans ((embed_multiply _ _).eqTrans
    ((qmul_congr embed_one (.eqRefl _)).eqTrans
      ((one_mul_canonical _ (embed_canonical _)).eqTrans (embed_negative _))))

theorem flipped_at (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coefficients (flipped F m) m) i ≐ qnegative (entry (coefficients F m) i) := by
  have k := slot_range m i hi
  have h := (singleton (flipped F m) m i hi).eqSymm.eqTrans
    ((read_at _ _ _ hi).eqTrans (singleton (ascending F m) m _ k))
  have t := (embed_congr (entry_congr (.eqRefl F) (slot_complement m i hi))).eqTrans
    (coefficient_lookup F m i hi).eqSymm
  exact (coefficient_lookup _ _ _ hi).eqTrans ((embed_congr h).eqTrans
    ((negated F m _ k).eqTrans (GaussianInverseBinomialRows.negative_congr t)))

private theorem negative_step (u z v : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (qnegative u) z) (qnegative v) ≐ qnegative (qadd (qmul u z) v) := by
  ipra_gauss_eq

theorem prefix_value (F m z j : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] horner (coefficients (flipped F m) m) z j ≐
      qnegative (horner (coefficients F m) z j) := by
  ipra_induct_upto j
  · have h : Γ ⊢[PRAAx] (qzero : PTm n) ≐ qnegative qzero := by ipra_gauss_eq
    exact (horner_zero _ _).eqTrans (h.eqTrans
      (GaussianInverseBinomialRows.negative_congr (horner_zero _ _)).eqSymm)
  · ipra_step [ih,hk] with [hj]
    exact (horner_succ _ _ _).eqTrans ((qadd_congr (qmul_congr ih (.eqRefl _))
      (flipped_at _ _ _ (le_trans hk hj))).eqTrans ((negative_step _ _ _).eqTrans
        (GaussianInverseBinomialRows.negative_congr (horner_succ _ _ _)).eqSymm))

theorem discrepancy (F m z : PTm n) : Γ ⊢[PRAAx]
    qsub (power z m) (scalarRead (ascending F m) m z) ≐ evaluate (original F m) z := by
  have a : Γ ⊢[PRAAx] scalarRead (ascending F m) m z ≐ qnegative (value F m z) :=
    (congrAp3 hornerF (coefficients_length (flipped F m) m) (.eqRefl _) (.eqRefl _)).eqTrans
      ((prefix_value F m z m (le_refl _)).eqTrans (GaussianInverseBinomialRows.negative_congr
        (congrAp3 hornerF (coefficients_length F m).eqSymm (.eqRefl _) (.eqRefl _))))
  refine Prf.eqTrans ?_ (TerminalGeneratorMonic.evaluation F m z).eqSymm
  ipra_rw [a]
  ipra_gauss_eq

#print axioms discrepancy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
