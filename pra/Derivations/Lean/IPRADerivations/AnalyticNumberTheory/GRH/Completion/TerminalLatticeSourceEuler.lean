import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceCanonical

/-! The Gaussian image of the Euler polynomial X F′ depends only
on the normalized coefficients. The same holds for the actual
remainder table, including every embedded coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open RationalGaussianEmbedding (embed embed_congr)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalLatticeCyclic (normalized subst_normalized)
open TerminalEulerRows (euler element ready subst_element)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem euler_values (F m : PTm n) :
    Γ ⊢[PRAAx] scalarRows (TerminalEulerRows.table (normalized F m) m) (succ m) ≐
      scalarRows (TerminalEulerRows.table F m) (succ m) := by
  refine (euler _ _).eqTrans (Prf.eqTrans ?_ (euler _ _).eqSymm)
  unfold polynomial coefficientRows
  ipra_congr (GaussianRationalEulerDerivative.eulerCoefficients
    (GaussianPolynomialMonicCompanion.monicValues (var 0) (var 1) (embed RationalGaussianEmbedding.scalarZero))
    (var 1) : PTm 2) with [normalized_rows F m,.eqRefl m]

private theorem entry_at (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] embed (cell (TerminalEulerRows.table F m) i zero) ≐
      entry (scalarRows (TerminalEulerRows.table F m) (succ m)) i := by
  unfold TerminalEulerRows.table
  exact (embed_congr (singleton _ _ _ hi)).eqTrans (TerminalCrossScalar.read _ _ _ hi).eqSymm

theorem euler_table (F m : PTm n) :
    Γ ⊢[PRAAx] matrix (TerminalEulerRows.table (normalized F m) m) (succ m) one ≐
      matrix (TerminalEulerRows.table F m) (succ m) one := by
  apply equal_matrix
  unfold embeddedEqual embeddedLine
  ipra_enter [hi,hj] using [TerminalEulerRows.subst_table,subst_normalized]
  ipra_scope [i,j] sh Δ shifting [F,m]
  ipra_rw [le_antisymm (Common.le_of_lt_succ hj) (zero_le j)]
  exact (entry_at _ _ _ hi).eqTrans ((entry_congr (euler_values F' m') (.eqRefl i)).eqTrans
    (entry_at _ _ _ hi).eqSymm)

private theorem stage_congr {A B H K m i : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) (d : Γ ⊢[PRAAx] H ≐ K) :
    Γ ⊢[PRAAx] entry (entry (GaussianPolynomialMonicHornerReduction.stage A H m zero zero (succ m)) i) zero ≐
      entry (entry (GaussianPolynomialMonicHornerReduction.stage B K m zero zero (succ m)) i) zero := by
  ipra_rw [e,d]

theorem euler_element (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] matrix (element (normalized F m) m) m one ≐ matrix (element F m) m one := by
  apply equal_matrix
  unfold embeddedEqual embeddedLine
  ipra_enter [hi,hj] with [hm] using [subst_element,subst_normalized]
  ipra_scope [i,j] sh Δ shifting [F,m]
  ipra_rw [le_antisymm (Common.le_of_lt_succ hj) (zero_le j)]
  refine (remainder_coefficient _ _ _ _ _ _ _ _ (ready (normalized F' m') m' hm) hi (zero_le _)).eqTrans
    (Prf.eqTrans ?_ (remainder_coefficient _ _ _ _ _ _ _ _ (ready F' m' hm) hi (zero_le _)).eqSymm)
  exact stage_congr (m := m') (i := i) (normalized_rows F' m') (euler_table F' m')

#print axioms euler_values
#print axioms euler_table
#print axioms euler_element

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
