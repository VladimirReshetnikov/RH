import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedNullityTranspose
import IPRADerivations.Algebra.FiniteFields.Words.CompanionDimension

/-! # Prime and extension dimensions of an invariant kernel

The count of maps from the field equals the number of kernel vectors.
The two descriptions by powers of p give the exact degree factor,
including when the kernel is trivial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_inj_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p f H m l Y U W : PTm n}

def kernelDimension (p f H m l Y U : PTm n) :=
  homDimension p (nullity p m l Y) f (kernelAction p m l Y U) H

ipra_subst kernelDimension [subst_homDimension,subst_nullity,subst_kernelAction]

theorem kernel_count (h : Γ ⊢[PRAAx] valid p f H)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (full : Γ ⊢[PRAAx] homCount p l f U (companionMatrix p f H) ≐ pw p l) :
    Γ ⊢[PRAAx] kernelCount p m l one Y ≐ pw (pw p f) (kernelDimension p f H m l Y U) := by
  have hp := prime_of_test h.andE₁
  have a := kernelAction_full hp h.andE₂.andE₁ (companion_matrix h) e full
  exact (kernelCount_nullity _ _ _ hp).eqTrans (a.eqSymm.eqTrans (homCount_dimension _ _ h))

theorem kernel_dimension (h : Γ ⊢[PRAAx] valid p f H)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (full : Γ ⊢[PRAAx] homCount p l f U (companionMatrix p f H) ≐ pw p l) :
    Γ ⊢[PRAAx] nullity p m l Y ≐ f * kernelDimension p f H m l Y U :=
  pw_inj_exp (base h) ((kernelCount_nullity _ _ _ (prime_of_test h.andE₁)).eqSymm.eqTrans
    ((kernel_count h e full).eqTrans (pw_pow _ _ _)))

#print axioms kernel_count
#print axioms kernel_dimension

end LeanProofs.IPRA.Algebra.FiniteFields
