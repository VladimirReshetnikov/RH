import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnits
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeight
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion
import IPRADerivations.Core.Chain

/-! # Packing the local residues of a rational matrix

The column index comes first in the packing program. Reduction is
compatible with equality of rational entries whenever both given
representatives have denominators prime to p. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_refl subtract_rationalEq_congr)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalMatrixAlgebra (matEq matEq_at subst_matEq integralRect subst_integralRect integralRect_at)
open RationalPrimeDivisibility

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B m d i j a b : PTm n}

private def residueCell : PTm 3 :=
  let z := sndT (var 2)
  scalarResidue (fstT (var 2)) (fstT z) (cell (sndT z) (var 1) (var 0))

def localPack (p k m d A : PTm n) :=
  pack residueCell (pw p k) m d (pairT p (pairT k A))

ipra_subst localPack [subst_pack,subst_ap2]

private theorem residueCell_at (p k A i j : PTm n) :
    Γ ⊢[PRAAx] inst3 residueCell j i (pairT p (pairT k A)) ≐ scalarResidue p k (cell A i j) := by
  ipra_eval! [residueCell,subst_scalarResidue,subst_cell]

theorem localPack_lt (k m d A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (localPack p k m d A) (size (pw p k) m d) :=
  pack_lt _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)

theorem localPack_at (k A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (pw p k) m (localPack p k m d A) i j ≐ scalarResidue p k (cell A i j) := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact ipra_chain [pack_at _ _ h hi hj,rem_of_eq (residueCell_at _ _ _ _ _),
    (Division.div_mod_of_lt (Common.pos_of_one_le h) (scalar_residue_lt p k _ hp)).andE₂]

theorem scalar_residue_zero (k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] scalarResidue p k scalarZero ≐ zero :=
  scalar_residue_nat p k zero hp (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)

theorem scalar_residue_one (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] le two (pw p k)) :
    Γ ⊢[PRAAx] scalarResidue p k scalarOne ≐ one :=
  scalar_residue_nat p k one hp h

theorem scalar_residue_congr (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p a) (hb : Γ ⊢[PRAAx] integral p b)
    (e : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] scalarResidue p k a ≐ scalarResidue p k b :=
  scalar_residue_eq_of_agreement hp ha hb (sDivisible_congr p k
    (subtract_rationalEq_congr e (rationalEq_refl b)).eqSymm (agree_self p k b hp))

theorem localPack_congr (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) (hb : Γ ⊢[PRAAx] integralRect p B m d)
    (e : Γ ⊢[PRAAx] matEq A B m d) :
    Γ ⊢[PRAAx] localPack p k m d A ≐ localPack p k m d B := by
  refine ext (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
    (localPack_lt _ _ _ _ hp) (localPack_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,ha,hb,e] using [Fermat.subst_prime,subst_integralRect,subst_matEq,
    subst_entry,subst_localPack,subst_ap2]
  exact ipra_chain [localPack_at _ _ hp hi hj,
    scalar_residue_congr _ hp (integralRect_at ha hi hj) (integralRect_at hb hi hj) (matEq_at e hi hj),
    ← localPack_at _ _ hp hi hj]

#print axioms localPack_lt
#print axioms localPack_at
#print axioms scalar_residue_zero
#print axioms scalar_residue_one
#print axioms scalar_residue_congr
#print axioms localPack_congr

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
