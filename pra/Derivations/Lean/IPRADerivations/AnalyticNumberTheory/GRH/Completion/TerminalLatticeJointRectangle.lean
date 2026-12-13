import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointRotation

/-! Identify every entry of each tested Hankel product. A wider
generator range buys the full observation with no assumptions on
integrality of the defining polynomial or the two operators. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticePolynomial (power subst_power power_zero power_succ power_canonical mapped)
open SpreadCodedMatrixAlgebra (rightMap_canonical rightMap_id_left)
open SpreadMatrixTrace (tr cyclic trace_eq)
open TerminalLatticeKrylov (sample col col_at col_orbit col_product)
open TerminalLatticeBlocks (vector seed repeatMatrix repeat_power vector_product full_orbit slice_same
  diagonalRow trace_vector)
open TerminalIndexedMatrix (lift)
open TerminalLatticePolynomial (exactTraces subst_exactTraces subst_mapped)
open TerminalLatticeBlocks (subst_repeatMatrix)
open TerminalLatticeKrylov (subst_col)
open TerminalIndexedMatrix (subst_lift)
open TerminalTraceRecovery (hankel subst_hankel nonsingular subst_nonsingular)
open TerminalLatticeDescent (limit subst_limit horizon subst_guard subst_run hankel_rank)
open TerminalLatticeMixed (orbit subst_orbit)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_entry (T A W X s m i k j : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m)
    (t : Γ ⊢[PRAAx] exactTraces A s T m)
    (h : Γ ⊢[PRAAx] mapped (inputs A s m) (lift X m) (repeatMatrix W s) (s*s) m) :
    Γ ⊢[PRAAx] cell (rightMap (lift (hankel T m) m) (lift (orbit X m j) m) m m m) i k ≐
      mixed A W s (k+i) j := by
  let Z := lift (orbit X m j) m
  have a := chain (post Z m (factor_hankel _ _ _ _ hs t)) (assoc _ _ _ _ _ _ _)
  have b := chain (slice_same a hk) (col_product _ _ _ _ _ _ hk)
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans ((read b hi (le_refl one)).eqTrans
    ((at_row _ _ _ _ _ _ hi).eqTrans (shifted_trace _ _ _ _ _ _ _ hs (at_column _ _ _ _ _ _ _ hs hk h))))

def width (m : PTm n) := pred (m+m)
ipra_subst width

theorem fit (m i k : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] lt (k+i) (width m) := by
  unfold width
  have e := Common.pos_of_one_le (Γ := Γ) (show Γ ⊢[PRAAx] le one (m+m) by
    ipra_le sl hi + sl (zero_le i) + sl (zero_le m))
  ipra_le sl hi + sl hk with natEq e

theorem full_observation (p T A W X s m j : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (t : Γ ⊢[PRAAx] exactTraces A s T m)
    (h : Γ ⊢[PRAAx] mapped (inputs A s m) (lift X m) (repeatMatrix W s) (s*s) m)
    (b : Γ ⊢[PRAAx] localLine p A W s (width m) j) :
    Γ ⊢[PRAAx] matIntegral p (rightMap (lift (hankel T m) m) (lift (orbit X m j) m) m m m) m m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hk] with [hs,t,h,b] using [subst_exactTraces,subst_mapped,subst_inputs,subst_lift,
    subst_repeatMatrix,subst_hankel,subst_orbit,subst_localLine,subst_width]
  ipra_scope [i,k] sh Δ
  have u := fit _ _ _ hi hk
  ipra_specialize b at (k+i) as q with [u] using [localLine,subst_qIntegral,subst_mixed]
  exact qDivisible_congr _ _ (full_entry _ _ _ _ _ _ _ _ _ hs hi hk t h).eqSymm q

#print axioms full_entry
#print axioms fit
#print axioms full_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
