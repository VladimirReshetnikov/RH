import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualLayer

/-! Express the transpose condition on the two live index ranges. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  scalarVector subst_scalarVector scalar_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries product_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LiftSubst (count subst_count exponent subst_exponent vector subst_vector initial subst_initial
  product subst_product expansion subst_expansion expanded subst_expanded coeff subst_coeff)
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open VectorGrid (read_row read_column)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjointRow (M L i U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    cell (Syn.shift M) (Syn.shift i) (var 0) ≐ cell (Syn.shift L) (var 0) (Syn.shift i))
ipra_subst adjointRow [Syn.subst_shift,Syn.shift_subst,subst_cell]

def adjoint (M L N U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ adjointRow (Syn.shift M) (Syn.shift L) (var 0) (Syn.shift U))
ipra_subst adjoint [Syn.subst_shift,Syn.shift_subst,subst_adjointRow]

theorem adjoint_at (M L N U i j : PTm n)
    (h : Γ ⊢[PRAAx] adjoint M L N U) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] cell M i j ≐ cell L j i := by
  have row : Γ ⊢[PRAAx] adjointRow M L i U := by
    ipra_elim h at i with [hi] using [adjoint,subst_adjointRow]
  ipra_elim row at j with [hj] using [adjointRow,subst_cell]

theorem reverse_adjoint (M L N U : PTm n) (h : Γ ⊢[PRAAx] adjoint M L N U) :
    Γ ⊢[PRAAx] adjoint L M U N := by
  unfold adjoint adjointRow
  ipra_enter [hj,hi] with [h] using [subst_adjoint,subst_cell]
  exact (adjoint_at _ _ _ _ _ _ h hi hj).eqSymm

#print axioms adjoint_at
#print axioms reverse_adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
