import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Congruence
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Specialization

/-!
# The endpoints of the substitution procedure

On the initial side the root choices are immaterial. On the final
side all variables are Zᵢʲ−I, independently of the old point.
Read both endpoints as evaluations of the original polynomial.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicPowers (argument subst_argument)
open RationalCyclotomicLattice (localValue subst_localValue)
open RationalMatrixHorner.Multivariate (value subst_value value_congr)
open RationalTableExt (sameList)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s i : PTm n}

def substitution (p U m H s R j : PTm n) := points p U m H zero s R j s
ipra_subst substitution [subst_points]

theorem substitution_at (p U m H R j : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (substitution p U m H s R j) i ≐ argument (rootAt p U m H R s i) m j :=
  point_new p U m H zero R j hi (coordinate_lt hi)

private theorem first (p U m H X s R j : PTm n) :
    Γ ⊢[PRAAx] sameList (points p U m H X s R j zero) X s := by
  unfold sameList
  ipra_enter [hi] using [subst_entry,subst_points]
  exact point_old _ _ _ _ _ _ _ hi (zero_le _)

private theorem last (p U m H X s R j : PTm n) :
    Γ ⊢[PRAAx] sameList (points p U m H X s R j s) (substitution p U m H s R j) s := by
  unfold sameList
  ipra_enter [hi] using [subst_entry,subst_points,subst_substitution]
  exact (point_new _ _ _ _ _ _ _ hi (coordinate_lt hi)).eqTrans
    (substitution_at _ _ _ _ _ _ hi).eqSymm

def cost (p U m H P X s d : PTm n) := localValue p U m H (value m P X s d)
ipra_subst cost [subst_localValue,subst_value]

theorem old_cost (p U m H D s d N R k : PTm n) :
    Γ ⊢[PRAAx] inst2 costs k (args p U m H D s d N R zero) ≐
      cost p U m H (polynomial D k) (original D k) s d := by
  refine (costs_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold target cost
  ipra_rw [value_congr _ _ _ (first _ _ _ _ _ _ _ _)] using [subst_localValue]

theorem new_cost (p U m H D s d N R k : PTm n) :
    Γ ⊢[PRAAx] inst2 costs k (args p U m H D s d N R s) ≐
      cost p U m H (polynomial D k) (substitution p U m H s R (exponent D k)) s d := by
  refine (costs_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold target cost
  ipra_rw [value_congr _ _ _ (last _ _ _ _ _ _ _ _)] using [subst_localValue]

def source (p U m H D s d : PTm n) := args p U m H D s d zero zero zero
ipra_subst source [subst_args]

def initialSum (p U m H D s d K : PTm n) := valSum costs K (source p U m H D s d)
ipra_subst initialSum [subst_valSum,subst_source]

theorem initialSum_eq (p U m H D s d N K R : PTm n) :
    Γ ⊢[PRAAx] valEq (total p U m H D s d N K R zero) (initialSum p U m H D s d K) := by
  refine valSum_congr _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_valEq,subst_inst2,subst_args,subst_source]
  exact valEq_of_eq ((old_cost _ _ _ _ _ _ _ _ _ _).eqTrans (old_cost _ _ _ _ _ _ _ _ _ _).eqSymm)

def estimate (p U m H P X s d R j C : PTm n) :=
  valLE (cost p U m H P (substitution p U m H s R j) s d)
    (valAdd (cost p U m H P X s d) (valFin one C))
ipra_subst estimate [subst_valLE,subst_cost,subst_substitution,subst_valAdd,subst_valFin]

theorem estimate_at {p U m H D s d N R S K C k : PTm n}
    (h : Γ ⊢[PRAAx] controlled (args p U m H D s d N S zero) (args p U m H D s d N R s)
      K (valFin one C)) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] estimate p U m H (polynomial D k) (original D k) s d R (exponent D k) C := by
  have a := valEq_of_eq (new_cost (Γ := Γ) p U m H D s d N R k)
  have b := valEq_of_eq (old_cost (Γ := Γ) p U m H D s d N S k)
  exact valLE_trans a.andE₂ (valLE_trans (controlled_at h hk)
    (valAdd_mono b.andE₁ (valLE_refl _)))

#print axioms substitution_at
#print axioms old_cost
#print axioms new_cost
#print axioms initialSum_eq
#print axioms estimate_at

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
