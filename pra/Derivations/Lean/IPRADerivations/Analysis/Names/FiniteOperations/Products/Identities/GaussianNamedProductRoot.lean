import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianNamedProductApartness
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Identities.GaussianNamedProductSquare
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Core.LogicTactics

/-! # Multiplying named square roots with certified lower bounds

The two square identities need only cross-equivalence. Each factor may
have its own sampling clock. The new lower bound is computed from the
two original bounds, independently of the names for the radicands. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedProductRoot

open_ipra

open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans subst_crossEquivalent)
open GaussianNameReciprocal (apart subst_apart)
open GaussianNamedProductApartness (height original_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def root (f g : PR 2) (a x u : PTm n) :=
  pointCN f x ⋏ apart f a x ⋏
    crossEquivalent (multiplyF f f) g (multiplyData f f x x) u

ipra_subst root [subst_pointCN,subst_apart,subst_crossEquivalent,subst_multiplyData]

theorem change_target {f g h : PR 2} {a x u v : PTm n}
    (r : Γ ⊢[PRAAx] root f g a x u)
    (eq : Γ ⊢[PRAAx] crossEquivalent g h u v) :
    Γ ⊢[PRAAx] root f h a x v :=
  .andI r.andE₁ (.andI r.andE₂.andE₁ (cross_trans _ _ _ _ _ _ r.andE₂.andE₂ eq))

theorem product {f g F G : PR 2} {a b x y u v : PTm n}
    (r : Γ ⊢[PRAAx] root f F a x u) (s : Γ ⊢[PRAAx] root g G b y v) :
    Γ ⊢[PRAAx] root (multiplyF f g) (multiplyF F G) (height a b)
      (multiplyData f g x y) (multiplyData F G u v) := by
  unfold root at r s
  ipra_rcases r as ⟨hf,ha,sqf⟩
  ipra_rcases s as ⟨hg,hb,sqg⟩
  exact .andI (multiply_fast _ _ _ _ hf hg) (.andI (original_apart _ _ _ _ _ _ hf hg ha hb)
    (cross_trans _ _ _ _ _ _ (GaussianNamedProductSquare.square_product f g x y hf hg)
      (NameTactics.multiply_cross sqf sqg)))

#print axioms change_target
#print axioms product

end LeanProofs.IPRA.Analysis.GaussianNamedProductRoot
