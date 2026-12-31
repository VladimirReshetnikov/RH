import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDot
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicVandermondeResidual
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm

/-! # Multiplication by a basis power in a monic quotient

The entry in column j of multiplication by Z^k is read from the
companion orbit at k + j. Only the two factors must have degree
less than m. The product may have degree at least m. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMonicCyclicBasis (orbit subst_orbit unitRows)
open GaussianMonicShiftedOrbit (orbit_table_cell)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (values_lookup)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement stage)
open GaussianRationalHorner (canonical canonical_congr horner_canonical qmul_canonical)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSingleTerm (sum_single othersZero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (embed embed_congr scalarZero embed_zero embed_one)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_dot (A m r k : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hc : Γ ⊢[PRAAx] canonical (cell A r k)) :
    Γ ⊢[PRAAx] scalarDot A (actionWeights (stdCol m k) m) m r zero ≐ cell A r k := by
  let W := actionWeights (stdCol m k) m
  have h := scalar_body_at (Γ := Γ) A W r zero k
  refine (sum_single scalarBody m k (scalarData A W r zero) hk ?_
    (canonical_congr h (qmul_canonical _ _))).eqTrans (h.eqTrans ?_)
  · unfold othersZero
    ipra_enter [hi,hne] with [hk] using [W,subst_scalarData,subst_actionWeights,subst_stdCol]
    have e := (action_weights_at (stdCol _ _) _ _ hi).eqTrans
      ((embed_congr (stdCol_off _ _ _ hi hk hne)).eqTrans embed_zero)
    exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _))
  · have e := (action_weights_at (Γ := Γ) (stdCol m k) m k hk).eqTrans
      ((embed_congr (stdCol_diag _ _ _ hk hk (.eqRefl _))).eqTrans embed_one)
    exact (qmul_congr (.eqRefl _) e).eqTrans (qmul_one_right _ hc)

theorem basis_action (F m i j k : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (action F (stdCol m (slot m k)) m) i j ≐
      entry (orbit (coefficientRows F m) m zero (embed scalarZero) (k+j)) (slot m i) := by
  have hr := slot_range m i hi
  have hs := slot_range m k hk
  have t : Γ ⊢[PRAAx] cell (actionOrbit F m j) (slot m i) (slot m k) ≐
      entry (orbit (coefficientRows F m) m zero (embed scalarZero) (k+j)) (slot m i) := by
    refine (orbit_table_cell (coefficientRows F m) m zero (embed scalarZero) m j _ _ hr hs).eqTrans ?_
    ipra_rw [slot_complement m k hk,add_comm j k] using [subst_entry,subst_orbit]
  have hc := canonical_congr t (canonical_congr
    (values_lookup (stage (coefficientRows F m) (unitRows m) m zero zero (k+j)) m
      (embed scalarZero) (slot m i) hr) (horner_canonical _ _ _))
  exact (action_dot F _ m i j hi hj).eqTrans ((basis_dot _ _ _ _ hs hc).eqTrans t)

#print axioms basis_dot
#print axioms basis_action

end LeanProofs.IPRA.Analysis.RationalMonicAction
