import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCoordinates

/-! A single determinant clears every entry of the computed
rational right inverse. Each cleared entry is a determinant of
a prime-integral replacement, including vanishing minors. -/

set_option autoImplicit false
set_option maxHeartbeats 385000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalTransposeRank (embedded)
open Primes (prime)
open RationalArithmetic (select_one select_zero multiply_guard)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow subst_integralMatrix determinant_integral)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_well_formed)
open TerminalIndexSplit (dilate dilate_entry subst_dilate scaleMatrix scaled_coordinates)
open TerminalIndexedCompanion (unit subst_unit integral_unit)
open TerminalIndexedMatrix (mul lift)
open TerminalLocalCoefficient (transfer)
open TerminalLocalReplacement (replace subst_replace cramer)
open TerminalLocalSolver (solve subst_solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adj (A m : PTm n) := dilate (determinant A m) (solve A (unit m) m) m
ipra_subst adj [subst_dilate,subst_solve,subst_unit,subst_determinant]

theorem integral_minor (p A m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralMatrix p A m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integralMatrix p (replace A (unit m) m i j) m := by
  unfold integralMatrix integralRow
  ipra_enter [hk,hl] with [hp,a,hj] using [Fermat.subst_prime,subst_integralMatrix,subst_unit,subst_replace]
  ipra_scope [k,l] sh Δ shifting [A,m,i,j]
  refine transfer _ (TerminalLocalReplacement.lookup A' (unit m') _ i' j' _ _ hk hl) ?_
  ipra_by_cases e : l ≐ i' with *
  · exact transfer _ (select_one _ _ _ (eqb_of_eq e)) (at_cell (integral_unit _ _ hp) hk hj)
  · exact transfer _ (select_zero _ _ _ (eqb_of_ne e)) (at_cell a hk hl)

theorem integral_adj (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) (a : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] integralMatrix p (adj A m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,hn,a] using [Fermat.subst_prime,subst_nonzero,subst_determinant,
    subst_integralMatrix,subst_adj]
  ipra_scope [i,j] sh Δ shifting [p,A,m]
  have full := GaussianRationalTransposeRank.embedded _ _ (TerminalLocalMinor.rank _ _ _ hp hn)
  have e := cramer A' (unit m') m' i j full hi hj
  have k := canonical_equal_of_embedding _ _ (determinant_well_formed _ _)
    (multiply_guard _ _) ((embed_eq_iff _ _).iffMpr e)
  exact transfer _ ((dilate_entry _ _ _ _ _ hi hj).eqTrans k.eqSymm)
    (determinant_integral _ _ _ hp (integral_minor _ _ _ _ _ hp a hj))

theorem adj_eq (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] same (mul (lift A m) (lift (adj A m) m) m) (scaleMatrix (determinant A m) m) m m := by
  have r := TerminalInverseColumn.solved A m (TerminalLocalMinor.rank _ _ _ hp hn)
  have s := multiply (refl (scaleMatrix (determinant A m) m) m m) r
  refine trans (scaled_coordinates _ _ _ _) (trans s ?_)
  unfold same TerminalIndexedMatrix.sameRow
  ipra_enter [hi,hj] using [subst_unit,TerminalIndexedMatrix.subst_mul,TerminalIndexedMatrix.subst_lift,
    TerminalIndexSplit.subst_scaleMatrix,subst_determinant]
  exact (TerminalIndexedScale.left _ _ _ _ _ hi hj).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (TerminalIndexedMatrix.get (TerminalLatticeMap.unit_matrix _) hi hj)).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
        ((GaussianRationalSyntheticDivision.qmul_congr (TerminalIndexedScale.entry _ _ _ _ hi hj)
          (.eqRefl _)).eqTrans ((GaussianRationalSyntheticDivision.qmul_congr
            (GaussianReciprocalHorner.qmul_one_right _
              (GaussianRationalFiberVandermonde.delta_canonical _ _)) (.eqRefl _)).eqTrans
            (TerminalIndexedScale.entry _ _ _ _ hi hj).eqSymm))))

#print axioms integral_adj
#print axioms adj_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
