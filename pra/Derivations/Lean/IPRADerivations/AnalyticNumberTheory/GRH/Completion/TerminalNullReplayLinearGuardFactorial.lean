import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardDual

/-! On a homogeneous word the source factorial and the multinomial weight combine into d!. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (rowVector factors fixedRow fixed_row_at fixedColumn fixed_column_at)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector coordinateBody coordinate_body_at)
open TerminalJetResidueProducts (rem_sum_factor)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open Products (fact)
open VectorJet (common common_clears cleared_agreement factors_at nat_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescale (m D f G : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode m) (multiply (natCode D) (multiply (natCode f) G)) ≐
      multiply (natCode (D*(f*m))) G := by
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  refine (multiply_congr (natCode_multiply _ _) (.eqRefl _)).eqTrans ?_
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  exact multiply_congr ((natCode_multiply _ _).eqTrans (natCode_congr (by ipra_ring))) (.eqRefl _)

theorem factorial_weight {Δ : List (Fm PTm 1)} (D d U j : PTm 1) (G : PTm 2)
    (h : Δ ⊢[PRAAx] degreeWord d U j d) :
    Δ ⊢[PRAAx] multiply (natCode (mask d U j))
      (multiply (natCode D) (inst2 (jetFunctional d U G) j (var 0))) ≐
      multiply (natCode (D * fact d)) (inst2 G j (var 0)) := by
  unfold jetFunctional
  rw [TerminalJetChain.source_at,TerminalJetDivisibility.exponents_at]
  simp only [slot_inst]
  have e : Δ ⊢[PRAAx] code d U j ≐ pairT j d := congrPairT h.andE₁ h.andE₂
  have m : Δ ⊢[PRAAx] mask d U j ≐ multiplicity d U j :=
    (congrMul (eqb_of_eq e) (.eqRefl _)).eqTrans (one_mul _)
  refine (multiply_congr (natCode_congr m) (.eqRefl _)).eqTrans ?_
  refine (rescale _ _ _ _).eqTrans (multiply_congr (natCode_congr (congrMul (.eqRefl _) ?_)) (.eqRefl _))
  exact (multinomial_exact _ _).andE₂.eqSymm.eqTrans (congrAp2 factF h.andE₂ (.eqRefl _))

#print axioms rescale
#print axioms factorial_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
