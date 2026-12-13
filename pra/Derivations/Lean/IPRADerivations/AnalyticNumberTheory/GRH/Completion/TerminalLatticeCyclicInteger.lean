import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicCanonical

/-! Construct the signed trace table by taking the diagonal of
each of the first 2m rational matrix powers. For an integral
matrix these are already integers. No numerical grid is read
by the resulting table program. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticeMixed (whole subst_whole whole_integer lifted_trace)
open TerminalLatticeJoint (lift_walk)
open TerminalLatticePolynomial (power subst_power)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalTraceRecovery (trace signed subst_trace)
open RationalGaussianEmbedding (embed embed_congr embed_recode subst_embed)
open RationalIntegerNormalization (integerCode integerCode_congr normalize normalize_integer)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalArithmetic (recode guard_congr)
open RationalSupMetric (denominatorOf numeratorOf)
open SpreadMatrixTrace (trace_eq tr subst_tr)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := fstT (whole (fstT (var 1)) (sndT (var 1)) (var 0))
def tableOf (X m : PTm n) := sequence body (m+m) (pairT X m)
ipra_subst tableOf

theorem integer_normal (a : ZT n) : Γ ⊢[PRAAx] normalize a one ≐ integerCode a :=
  normalize_integer a a one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))

theorem trace_guard (T j : PTm n) : Γ ⊢[PRAAx] wellFormed (trace T j) :=
  guard_congr (integer_normal _).eqSymm (normalize_well_formed _ _ (le_refl one))

theorem packed_at (X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (m+m)) :
    Γ ⊢[PRAAx] ZT.eq (signed (tableOf X m) i) (numeratorOf (whole X m i)) := by
  have e : Γ ⊢[PRAAx] entry (tableOf X m) i ≐ fstT (whole X m i) := by
    refine (sequence_decode body (x := pairT X m) hi).eqTrans ?_
    ipra_eval [body,subst_whole]
  exact (congrAdd (congrFst e) (.eqRefl _)).eqTrans (congrAdd (.eqRefl _) (congrSnd e).eqSymm)

theorem direct_trace (X m j : PTm n) (hx : Γ ⊢[PRAAx] integerMatrix X m)
    (hj : Γ ⊢[PRAAx] lt j (m+m)) :
    Γ ⊢[PRAAx] embed (trace (tableOf X m) j) ≐ tr (power (lift X m) m j) m := by
  have r := embed_recode (Γ := Γ) (whole X m j)
  unfold recode at r
  have d := whole_integer X m j hx
  ipra_rw [d] at r
  have a := (integerCode_congr (packed_at X m j hj)).eqTrans (integer_normal _).eqSymm
  exact (embed_congr a).eqTrans (r.eqTrans
    ((lifted_trace _ _).eqSymm.eqTrans (trace_eq (lift_walk _ _ _))))

theorem direct_table (X m : PTm n) (hx : Γ ⊢[PRAAx] integerMatrix X m) :
    Γ ⊢[PRAAx] initial (lift X m) m (tableOf X m) m := by
  unfold initial
  ipra_enter [hj] with [hx] using [subst_integerMatrix,subst_embed,subst_trace,subst_tableOf,subst_tr,
    subst_power,subst_lift]
  exact direct_trace _ _ _ hx hj

#print axioms integer_normal
#print axioms trace_guard
#print axioms packed_at
#print axioms direct_trace
#print axioms direct_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
