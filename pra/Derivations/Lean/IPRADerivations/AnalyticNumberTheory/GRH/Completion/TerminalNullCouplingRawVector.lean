import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawRow

/-! Evaluate any coordinate of the uncorrected exponential sum over a finite free module. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalFubini (rowBody row_body_at row_entry)
open TerminalJetResidueProducts (rem_sum_factor)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weighted_coordinate_as_residue_sum
  scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

def component (Z : PTm 2) (l : PTm 1) := entry Z (Syn.shift l)

def atCoordinate (l : PTm 1) : SourcePlan := {s with scalar := component s.scalar l}

/-- Use the original exponential denominator and the full twisted
numerator vectors Z, before projecting or dividing by any prime powers. -/
def rawVector (b d j F : PTm 1) (Z : PTm 2) :=
  let w := rowBody (s.rawMatrix a b d one)
  let v := inst2 Z (var 0 : PTm 2) (sndT (var 1))
  weightedVector w v (pw a.p (d+d)) F s.size (pairT j (var 0))

theorem raw_coordinate {Δ : List (Fm PTm 1)} (b d j F l : PTm 1) (Z : PTm 2)
    (hl : Δ ⊢[PRAAx] lt l F) :
    Δ ⊢[PRAAx] entry (s.rawVector a b d j F Z) l ≐
      rem (s.rawSum a b d j (component Z l)) (pw a.p (d+d)) := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (weighted_coordinate_as_residue_sum _ _ _ _ _ _ _ _ ?_)
  ipra_enter [_ht]
  have pull (i x : PTm 2) : inst2 (inst2 Z (var 0 : PTm 2) (sndT (var 1))) i x =
      inst2 Z i (sndT x) := by
    change Syn.subst ![i,x] (inst2 Z (var 0 : PTm 2) (sndT (var 1))) = _
    simp only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← row_body_at,← row_body_at,pull]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (congrMul (row_entry _ _ _ _)
    (entry_congr (congrInst2 _ (.eqRefl _) (snd_pair _ _)) (.eqRefl _))).eqSymm)
  have index (f : PTm 2) : inst2 f (var 0 : PTm 2) (var 1) = f := by
    simpa only [Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] using source_index f
  rw [raw_matrix_at,raw_matrix_at,index,index,index]
  unfold rawFactors component Syn.shift
  ipra_ring

end SourcePlan

#print axioms SourcePlan.raw_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
