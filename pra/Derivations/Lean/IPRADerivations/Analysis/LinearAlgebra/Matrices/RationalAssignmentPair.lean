import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueForms
import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateOrbit
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentStabilizer

/-! # Refinements for a vector pair at an unassigned place -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit (subst_compatible)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
  (pairing orbitData subst_orbitData compatible_of_orbit)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p V : PTm 2} {q d G M f L u z j a b k t x : PTm n}

def geometry (p V : PTm 2) (G q d u M j z t k a b : PTm n) :=
  neg (zero ≐ a) ⟶ neg (zero ≐ b) ⟶
    orbitData p (orbit V primal) (orbit V dual) G q d u (request a b k j M z t)

ipra_subst geometry

theorem conditions_at_place
    (hp : Γ ⊢[PRAAx] prime q)
    (act : Γ ⊢[PRAAx] laws p V G (radix M) f L u z)
    (hj : Γ ⊢[PRAAx] lt j f)
    (left : Γ ⊢[PRAAx] records V primal (orbit V primal) G (radix M) j z (request a b k j M z t))
    (right : Γ ⊢[PRAAx] records V dual (orbit V dual) G (radix M) j z (request a b k j M z t))
    (h : Γ ⊢[PRAAx] orbitData p (orbit V primal) (orbit V dual) G q d u (request a b k j M z t)) :
    Γ ⊢[PRAAx] conditions p pairing (orbit V primal) (orbit V dual)
      G (pw q d) q u (request a b k j M z t) := by
  unfold conditions rowCondition
  ipra_enter [hg,hh] with [hp,act,hj,left,right,h] using [subst_prime,subst_laws,
    subst_records,subst_radix,subst_request,subst_orbitData,subst_compatible,subst_inst2,subst_pairT]
  exact compatible_of_orbit hp h hg hh
    (stabilizes_of_laws act hg hh hj left.andE₂.andE₁ left.andE₁)
    (stabilizes_of_laws act hg hh hj right.andE₂.andE₁ right.andE₁)

theorem refinements_at_place
    (hp : Γ ⊢[PRAAx] prime q) (hM : Γ ⊢[PRAAx] le one M)
    (act : Γ ⊢[PRAAx] laws p V G (radix M) f L u z)
    (small : Γ ⊢[PRAAx] lt (size (radix M) f x) f)
    (ha : Γ ⊢[PRAAx] lt a M) (hb : Γ ⊢[PRAAx] lt b M)
    (h : Γ ⊢[PRAAx] geometry p V G q d u M (firstVacant (radix M) f x) z t k a b) :
    Γ ⊢[PRAAx] refinements p (fixer V) rank (refineAt primal) (refineAt dual) pairing
      (orbit V primal) (orbit V dual) (pred (pw (radix M) f)) G (pw q d) q u
      (params (radix M) f z) x (pairT k (atPlace (firstVacant (radix M) f x) M z t)) a b := by
  have hr : Γ ⊢[PRAAx] le one (radix M) := le_trans hM (le_add_left _ _)
  dsimp only [refinements]
  ipra_enter [neA,neB] with [hp,hr,act,small,ha,hb,h]
  have left := primal_records V G b k (firstVacant (radix M) f x) z t ha neA
  have right := dual_records V G a k (firstVacant (radix M) f x) z t hb neB
  exact .andI (conditions_at_place hp act (vacant small).andE₁ left right ((h.impE neA).impE neB))
    (.andI (child_of_records hr small left) (child_of_records hr small right))

#print axioms refinements_at_place

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
