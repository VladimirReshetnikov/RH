import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborColumnImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLineMembership

/-! Test reverse membership by zero products on the local generators.

Write P for the positive matrix and Aᵀ for the other split matrix.
Then (u,w) belongs exactly when A u and Pᵀ w vanish modulo p².
For the converse, a sparse vector killed by the pivot row of A has
a computed preimage under P. Thus w kills every such sparse vector,
including for the zero mark. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrthogonalLines

open_ipra
open SpreadNeighborBasisChange (Basis size inverse negative positive generated subst_size subst_inverse)
open SpreadNeighborGenerator (position subst_position inside)
open SpreadNeighborKernel (annihilates subst_annihilates)
open SpreadNeighborMatrix (transpose rows)
open SpreadNeighborSplit (from_dual vanishes)
open SpreadNeighborAdjunction (orthogonal subst_orthogonal zero_image)
open SpreadNeighborTest (test detects)
open SpreadNeighborLocalMap (change)
open SpreadNeighborLineMembership (line local_test)
open SpreadNeighborBasisProgram (assembled checked unitAt subst_unitAt)
open SpreadNeighborBasisProducts (AB)
open SpreadNeighborPositivePreimage (vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def products (H : Basis) (u w : PTm 2) (p i z y : PTm n) :=
  orthogonal u (transpose (negative H)) p i y z ⋏ orthogonal w (positive H) p i y z

ipra_subst products [subst_orthogonal]

variable {p i z y : PTm n} {P I K : PTm 1}

theorem necessary (H : Basis) (u w : PTm 2) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] size H p i z) (g : Γ ⊢[PRAAx] inverse H p i z)
    (r : Γ ⊢[PRAAx] line H u w p i z y) :
    Γ ⊢[PRAAx] products H u w p i z y := by
  have m := from_dual _ _ _ _ _ _ _ _ hp ((local_test H u w p i z y hp).andE₁.impE r)
  ipra_obtain ⟨multiple,killed⟩ := m
  refine .andI ?_ ?_
  · ipra_enter [ht] with [hp,killed] using [Fermat.subst_prime,subst_annihilates,subst_position]
    exact vanishes _ _ _ _ _ _ _ _ _ hp.andE₁ (rows _ _ _ _ _ _ _ _ hp (generated H _ _ _) ht) killed
  · ipra_enter [hk] with [hp,h,g,multiple] using [Fermat.subst_prime,subst_size,subst_inverse,
      subst_annihilates,SpreadNeighborPlaces.subst_multiple,SpreadNeighborReflexive.subst_coefficient,
      subst_position]
    exact change hp.andE₁ (AB H _ _ _ _ _ hp h g (inside H.mark _ _ _)) multiple

theorem detects_of_columns (v r w : PTm 2) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i)
    (hk : Γ ⊢[PRAAx] lt (inst1 K z) (succ i))
    (hu : Γ ⊢[PRAAx] unitAt r (inst1 K z) z p)
    (g : Γ ⊢[PRAAx] orthogonal w (positive (assembled v r P I K)) p i y z) :
    Γ ⊢[PRAAx] detects (transpose (negative (assembled v r P I K))) w p i
      (pairT (position v p i z) z) y := by
  ipra_enter [m] with [hp,a,b,hk,hu,g] using [Fermat.subst_prime,subst_inst1,subst_unitAt,
    subst_orthogonal,subst_annihilates,subst_position]
  have inv := checked v r K hp.andE₁ a b (.eqRefl _) hk hu
  have pre := SpreadNeighborColumnImage.lift v r test P I K hp.andE₁ a b hk hu inv m
  exact change hp.andE₁ (zero_image _ _ (vector (assembled v r P I K) K test) _ _ _ _ _ hp.andE₁ g) pre

theorem sufficient (v r u w : PTm 2) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i)
    (hk : Γ ⊢[PRAAx] lt (inst1 K z) (succ i))
    (hu : Γ ⊢[PRAAx] unitAt r (inst1 K z) z p)
    (g : Γ ⊢[PRAAx] products (assembled v r P I K) u w p i z y) :
    Γ ⊢[PRAAx] line (assembled v r P I K) u w p i z y := by
  refine (local_test _ _ _ _ _ _ _ hp).andE₂.impE
    (.andI (detects_of_columns v r w hp a b hk hu g.andE₂) ?_)
  have h := g.andE₁
  have hj := inside (Γ := Γ) (assembled v r P I K).mark p i z
  ipra_elim h at (position (assembled v r P I K).mark p i z) with [hj] using [subst_annihilates]

#print axioms sufficient
#print axioms necessary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrthogonalLines
