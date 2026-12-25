import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSingleSample
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumn
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.Multiplication

/-! # Reading a polynomial column at a sampled cyclotomic generator -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open CharacterRootObservation (rootSample_canonical)
open GaussianPolynomialMultiplicationMatrix (slot slot_pred slot_range)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalFunctionalPairing (sampleSum sampleTerm sampleTerm_at sample_single sample_congr)
open RationalGaussianEmbedding (embed_congr)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPowerColumn (ascending subst_ascending ascending_at ascending_standard)
open RationalStarAlgebraTraceForm (stdCol)
open TerminalVacuumCyclotomicEvaluation (body data body_at subst_data)
open TerminalVacuumCyclotomicMultiplication (observation)
open TerminalVacuumCyclotomicPowers (observed subst_observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase : PTm 3 :=
  observed (fstT (var 2)) (sndT (var 2)) (var 1) (var 0)

theorem phase_at (p P a i : PTm n) :
    Γ ⊢[PRAAx] inst3 phase i a (pairT p P) ≐ observed p P a i := by
  ipra_eval [phase,subst_observed]

private theorem summand (G p P a : PTm n) {i h : PTm n} (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] inst2 body i (data (scalarRows G h) (pred h) p P a) ≐
      inst2 (sampleTerm phase) i (pairT a (pairT (pairT p P) (ascending G h))) := by
  have hh := le_trans (Common.one_le_succ i) hi
  have coeff := (entry_congr (.eqRefl (scalarRows G h)) (slot_pred h i hh).eqSymm).eqTrans
    ((RationalScalarRows.row_value G h _ (slot_range h i hi)).eqTrans
      (embed_congr (ascending_at G hi)).eqSymm)
  exact (body_at _ _ _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (phase_at p P a i).eqSymm coeff).eqTrans (sampleTerm_at phase _ _ _ _).eqSymm))

theorem observation_sum (G p P a : PTm n) {h : PTm n} (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] observation G h p P a ≐ sampleSum phase h a (pairT p P) (ascending G h) := by
  refine (sum_index_congr body (Common.pos_of_one_le hh).eqSymm
    (.eqRefl (data (scalarRows G h) (pred h) p P a))).eqTrans ?_
  unfold sampleSum
  ipra_qsum_congr [hi] using [subst_data,subst_scalarRows,PTm.subst_pred,subst_ascending,subst_pairT]
  exact summand _ _ _ _ hi

theorem observation_standard (p P a : PTm n) {b h : PTm n} (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] observation (stdCol h (slot h b)) h p P a ≐ observed p P a b := by
  have hh := le_trans (Common.one_le_succ b) hb
  have hit := phase_at (Γ := Γ) p P a b
  have canon := canonical_congr hit (rootSample_canonical _ _ _)
  exact (observation_sum _ p P a hh).eqTrans
    ((sample_congr phase _ _ (ascending_standard hb)).eqTrans
      ((sample_single phase _ _ hb canon).eqTrans hit))

#print axioms phase_at
#print axioms observation_sum
#print axioms observation_standard

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
