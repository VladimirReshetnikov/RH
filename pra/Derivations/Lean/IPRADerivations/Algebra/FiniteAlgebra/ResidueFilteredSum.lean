import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold
import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # Summing a fixed residue vector over a filtered list

Read a test at each index and act on a fixed vector by its sign bit.
The result is scalar multiplication by the number of retained indices.
No division is needed at the residue modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra exports
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (scalarVector subst_scalarVector scalar_vector_multiply)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sum_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold residue_vector_sum_fold_zero residue_vector_sum_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M : PTm n}

def hitData (M D x V : PTm n) := pairT (pairT M D) (pairT x V)

def onHit (K : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  scalarVector (fstT a) (sndT a) (sg (inst2 K (var 0) (fstT b))) (sndT b)

def sumHits (K : PTm 2) (M D N x V : PTm n) :=
  residueVectorSumFold (onHit K) M D N (hitData M D x V)

ipra_subst hitData
ipra_subst sumHits [subst_residueVectorSumFold,subst_hitData]

theorem onHit_at (K : PTm 2) (M D i x V : PTm n) :
    Γ ⊢[PRAAx] inst2 (onHit K) i (hitData M D x V) ≐
      scalarVector M D (sg (inst2 K i x)) V := by
  ipra_eval [onHit,hitData,subst_scalarVector,sg,subst_inst2]
  change Γ ⊢[PRAAx] scalarVector M D (sg (inst2 K i (fstT (sndT (hitData M D x V))))) V ≐ _
  unfold hitData
  ipra_rw [snd_pair,fst_pair] using [subst_scalarVector,sg,subst_inst2]

theorem sum_hits (K : PTm 2) (D N x V : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] sumHits K M D N x V ≐ scalarVector M D (rank K N x) V := by
  ipra_induct N using [subst_sumHits,subst_scalarVector,rank]
  · ipra_rw [rank_zero K] using [subst_scalarVector]
    exact (residue_vector_sum_fold_zero _ _ _ _).eqTrans
      (scalar_vector_dvd _ _ _ _ hM (rem_zero _)).eqSymm
  ipra_step [ih] with [hM] using [subst_sumHits,subst_scalarVector,rank]
  ipra_rw [rank_succ K] using [subst_scalarVector]
  exact (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans
    ((sum_congr _ _ ih (onHit_at K _ _ _ _ _)).eqTrans (scalar_add_vec _ _ _ _ _ hM).eqSymm)

theorem sum_hits_weighted (K : PTm 2) (D N x a V : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] sumHits K M D N x (scalarVector M D a V) ≐
      scalarVector M D (a * rank K N x) V := by
  ipra_rw [sum_hits K _ _ _ _ hM,scalar_vector_multiply _ _ _ _ _ hM,
    mul_comm (rank K N x) a] using [subst_scalarVector]

#print axioms onHit_at
#print axioms sum_hits
#print axioms sum_hits_weighted

end LeanProofs.IPRA.Algebra.FiniteAlgebra
