import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSpot

/-! Read grades, coordinates, charges and integral factors from
ordinary two-dimensional tables at the selected slot and degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableItem (X a z : PTm n) := entry (entry X a) z
ipra_subst tableItem

def spotRead (p N J m R k i t X j : PTm n) :=
  tableItem X (spotSlot p N J m R i t j) (spotDegree p N J m R k i t j)
ipra_subst spotRead

private def vectorRaw : PTm 10 :=
  spotRead (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 0)

private def vectorBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 8 (var 1))) vectorRaw

def spotVector (p N J m R k i t X : PTm n) :=
  sequence vectorBody i (pairT p (pairT N (pairT J (pairT m (pairT R (pairT k (pairT i (pairT t X))))))))
ipra_subst spotVector

theorem spot_vector_at (p N J m R k i t X j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] entry (spotVector p N J m R k i t X) j ≐ spotRead p N J m R k i t X j := by
  refine (sequence_decode _ hj).eqTrans
    ((subst_pairVector_eq (k := 8) vectorRaw j ![p,N,J,m,R,k,i,t,X]).eqTrans ?_)
  unfold vectorRaw
  rw [subst_spotRead]
  simp only [Syn.subst_var]
  exact .eqRefl _

def spotVectors (p N J m R k i t G Z C U : PTm n) :=
  pairT (pairT (spotVector p N J m R k i t G) (spotVector p N J m R k i t Z))
    (pairT (spotVector p N J m R k i t C) (spotVector p N J m R k i t U))
ipra_subst spotVectors

#print axioms spot_vector_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
