import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicFrame

/-!
# A concrete action for the local cyclotomic gauge

Use multiplication by the first power in the integral cyclotomic basis
of conductor p^(H+1). We only need positive H, which ensures this basis
contains the first power even at p=2.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lt_pw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power subst_power power_mul orbitSum subst_orbitSum)
open RationalCyclotomic (basis subst_basis integer_basis)
open RationalIntegralBlocks (integerBasis_at integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation (period_of_sum free_of_sum)
open RationalMetricGraph (cyclotomic_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H : PTm n}

theorem action_of_sum (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] integralRect p U m m)
    (z : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p H)) m p) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] action p U m H := by
  refine .andI x (.andI ?_ (free_of_sum hp z))
  ipra_rw [pw_succ,mul_comm (pw p H) p] using [subst_matEq,subst_power]
  exact matEq_trans (matEq_symm (power_mul _ _ _ _)) (period_of_sum z)

def generator (p m H : PTm n) := entry (basis m (pw p H)) one
ipra_subst generator [subst_entry,subst_basis]

theorem degree_gt_one (hp : Γ ⊢[PRAAx] prime p)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p H) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] lt one m := by
  have a := Common.pos_of_two_le hp.andE₁
  have b : Γ ⊢[PRAAx] le one (pred p) := by ipra_le sl hp.andE₁ with natEq a
  ipra_le sl hh + sl (lt_pw hp.andE₁ H) + 𝔞 (pw p H)*sl b with -natEq dim

theorem generator_action (hp : Γ ⊢[PRAAx] prime p)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p H) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] action p (generator p m H) m H := by
  have d := dim.eqTrans (mul_comm _ _)
  have hs := pw_one_le (le_trans Common.one_le_two hp.andE₁) H
  have hm := degree_gt_one hp dim hh
  refine action_of_sum hp (integral_of_integer hp (integerBasis_at (integer_basis hs d) hm)) ?_
  have z := cyclotomic_sum hs d hm
  ipra_rw [← Common.pos_of_two_le hp.andE₁] at z using [subst_matEq,subst_orbitSum]
  exact z

#print axioms action_of_sum
#print axioms degree_gt_one
#print axioms generator_action

end LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
