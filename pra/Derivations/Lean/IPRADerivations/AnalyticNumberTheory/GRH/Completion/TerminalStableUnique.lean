import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedChange

/-! Compute the unique matrix of the original action on a nonsingular basis, up to rational equality. -/

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalPrimeValuation (nonzero subst_nonzero ratio subst_ratio congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product determinant_product)
open TerminalIndexedMatrix (lift subst_lift refl symm compose assoc trans mul same sameRow lift_product)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticeSpan (coords subst_coords solved equal_det)
open TerminalWeightedOrbit (maps subst_maps)
open TerminalWeightedScalar (matrix row get subst_matrix)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalGaussianEmbedding (embed_eq_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def action (A B m : PTm n) := coords B (product A B m) m
ipra_subst action [subst_coords,subst_product]

theorem computed (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] maps A B (action A B m) m :=
  trans (symm (lift_product A B m)) (solved p B (product A B m) m hp hn)

private theorem undo (p B T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] same (mul (lift (inverse B m) m) (mul (lift B m) (lift T m) m) m) (lift T m) m := by
  have e := symm (assoc (lift (inverse B m) m) (lift B m) (lift T m) m (Γ := Γ))
  have collapse := compose (left_inverse p B m hp hn) (refl (lift T m) m)
  exact trans (trans e collapse) (left_unit p T m hp)

theorem cancel (p B U V m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (e : Γ ⊢[PRAAx] same (mul (lift B m) (lift U m) m) (mul (lift B m) (lift V m) m) m) :
    Γ ⊢[PRAAx] same (lift U m) (lift V m) m := by
  have move := compose (refl (lift (inverse B m) m) m) e
  have step := trans (symm (undo p B U m hp hn)) move
  exact trans step (undo p B V m hp hn)

theorem unique (p A B U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (h : Γ ⊢[PRAAx] maps A B U m) :
    Γ ⊢[PRAAx] same (lift (action A B m) m) (lift U m) m :=
  cancel p B (action A B m) U m hp hn (trans (symm (computed p A B m hp hn)) h)

theorem change_prices (p c U V m : PTm n) (e : Γ ⊢[PRAAx] same (lift U m) (lift V m) m)
    (v : Γ ⊢[PRAAx] matrix p c V m) : Γ ⊢[PRAAx] matrix p c U m := by
  unfold matrix row
  ipra_enter [hi,hj] with [e,v] using [subst_lift,TerminalIndexedMatrix.subst_same,subst_matrix]
  ipra_scope [i,j] sh Δ shifting [U,V,m]
  have eq := (matrix_lookup U' m' m' i j hi hj).eqSymm.eqTrans
    ((TerminalIndexedMatrix.get e hi hj).eqTrans (matrix_lookup V' m' m' i j hi hj))
  exact TerminalWeightedChange.transfer _ _ _ _ ((embed_eq_iff _ _).iffMp eq) (get _ _ _ _ _ _ v hi hj)

#print axioms computed
#print axioms cancel
#print axioms unique
#print axioms change_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
