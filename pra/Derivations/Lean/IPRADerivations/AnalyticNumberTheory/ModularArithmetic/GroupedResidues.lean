import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveResidues
import IPRADerivations.Foundations.FilteredGroupTests

/-! # Grouping the reduced residues by two tests

Inputs to the tests are actual representatives below the modulus.
The output permutation acts on the shorter interval below its totient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (threeToRank rankToThree three_permutation threeLabel permutation_size)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.PermutationTables (sitePermutation site_map_at)
open PrimitiveResidues (unit_count label_exponent)
open Totient (phi totBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i : PTm n} (F G : PTm 2) (Q y z : PTm n)

def toIncreasing := threeToRank totBody F G Q Q y z
def toGrouped := rankToThree totBody F G Q Q y z

theorem grouped_sites :
    Γ ⊢[PRAAx] sitePermutation (toIncreasing F G Q y z) (toGrouped F G Q y z) (phi Q) :=
  permutation_size (unit_count Q) (three_permutation totBody F G Q Q y z)

theorem grouped_label (hi : Γ ⊢[PRAAx] lt i (phi Q)) :
    let u := entry (toIncreasing F G Q y z) i
    Γ ⊢[PRAAx] lt u (phi Q) ⋏ label Q u ≐ threeLabel totBody F G Q Q y z i := by
  have h := (site_map_at _ _ _ _ (grouped_sites F G Q y z).andE₁ hi).andE₁
  exact .andI h (label_exponent _ _ h)

#print axioms grouped_sites
#print axioms grouped_label

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
