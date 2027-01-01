import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitPermutation
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! # Permutations indexed by reduced residues

Each index below the totient determines a unit and hence a permutation
of the same index set. The inverse table uses the computed Bézout inverse.
The labels of the image indices recover both modular multiplications. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.PermutationTables (sitePermutation)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D r i : PTm n}

theorem label_inverse (hr : Γ ⊢[PRAAx] lt r (phi D)) :
    let a := label D r
    Γ ⊢[PRAAx] le one D ⋏ rem (a * PowerResidue.inv a D) D ≐ rem one D := by
  have hD := le_trans (Common.one_le_succ _) (below D r hr)
  exact .andI hD (PowerResidue.inv_spec_of_pos (Common.pos_of_one_le hD)
    (Gcd.coprime_symm (unit_label D r hD hr)))

theorem label_permutation (hr : Γ ⊢[PRAAx] lt r (phi D)) :
    let a := label D r
    Γ ⊢[PRAAx] sitePermutation (unitAction D a) (unitAction D (PowerResidue.inv a D)) (phi D) := by
  have h := label_inverse hr
  exact unit_action_permutation _ _ _ h.andE₁ h.andE₂

theorem label_permutations (D : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (phi (Syn.shift D)) ⟶
      let H := Syn.shift D
      let a := label H (var 0)
      sitePermutation (unitAction H a) (unitAction H (PowerResidue.inv a H)) (phi H)) := by
  ipra_enter [hr]
  exact label_permutation hr

theorem label_permutation_read (hr : Γ ⊢[PRAAx] lt r (phi D)) (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    let a := label D r
    let j := entry (unitAction D a) i
    Γ ⊢[PRAAx] lt j (phi D) ⋏ label D j ≐ rem (a * label D i) D := by
  have h := label_inverse hr
  exact unit_action_label _ _ _ _ h.andE₁ h.andE₂ hi

theorem label_inverse_read (hr : Γ ⊢[PRAAx] lt r (phi D)) (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    let b := PowerResidue.inv (label D r) D
    let j := entry (unitAction D b) i
    Γ ⊢[PRAAx] lt j (phi D) ⋏ label D j ≐ rem (b * label D i) D := by
  have h := label_inverse hr
  exact unit_action_label D _ _ i h.andE₁ ((rem_of_eq (mul_comm _ _)).eqTrans h.andE₂) hi

#print axioms label_inverse
#print axioms label_permutation
#print axioms label_permutations
#print axioms label_permutation_read
#print axioms label_inverse_read

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
