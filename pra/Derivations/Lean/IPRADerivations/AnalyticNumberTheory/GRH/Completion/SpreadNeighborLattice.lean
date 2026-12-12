import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedIdentity

/-! Relative integral isometries from split charts.

We keep a family of M forms. The ordinary
trace alone need not distinguish Hermitian isometry classes. One may
store the matrices of Tr(α h) for an entire basis of scalars α.
The ambient tables are scaled by p² and the common target tables
are unscaled, matching the normalization of the integral images.
The classifying property of those tables is a separate input. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLattice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same chain assoc)
open SpreadInducedAction (identity_of_same)
open SpreadNeighborCongruence (Split code)
open SpreadNeighborIntegral (lattice subst_lattice coordinates subst_coordinates integral subst_integral)
open SpreadNeighborTraceForm (pull subst_pull restored_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preserves (T : PTm 2) (M N t u F : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    same (pull (inst2 T (var 0) (Syn.shift u)) (Syn.shift F) (Syn.shift N))
      (inst2 T (var 0) (Syn.shift t)) (Syn.shift N) (Syn.shift N))

def inverse (F G N : PTm n) := identityCells (rightMap G F N N N) N ⋏
  identityCells (rightMap F G N N N) N

def realizes (D : Split) (T : PTm 2) (p i f M N x y t F G : PTm n) :=
  lattice D p i f N x y F ⋏ coordinates D p i f N x y G ⋏
    preserves T M N (pairT zero t) (pairT one y) F

def isometry (T : PTm 2) (M N t u X Y : PTm n) :=
  integral X N ⋏ integral Y N ⋏ inverse X Y N ⋏
    preserves T M N (pairT zero t) (pairT zero u) X

ipra_subst preserves [Syn.subst_shift,Syn.shift_subst,subst_same,subst_pull]
ipra_subst inverse [subst_identityCells,subst_rightMap]
ipra_subst realizes [subst_lattice,subst_coordinates,subst_preserves]
ipra_subst isometry [subst_integral,subst_inverse,subst_preserves]

variable {D : Split} {T : PTm 2} {p i f M N x x' y t u v F G H K : PTm n}

theorem product (a : Γ ⊢[PRAAx] identityCells (rightMap G F N N N) N)
    (b : Γ ⊢[PRAAx] identityCells (rightMap H K N N N) N) :
    Γ ⊢[PRAAx] identityCells (rightMap (rightMap G H N N N) (rightMap K F N N N) N N N) N :=
  identity_of_same (chain (assoc G H _ N N N N) (restored_product b G F)) a

theorem relative (h : Γ ⊢[PRAAx] identityCells (rightMap H K N N N) N)
    (a : Γ ⊢[PRAAx] preserves T M N t v F) (b : Γ ⊢[PRAAx] preserves T M N u v H) :
    Γ ⊢[PRAAx] preserves T M N t u (rightMap K F N N N) := by
  ipra_enter [hl] with [h] using [subst_rightMap,subst_identityCells,subst_pull,subst_same]
  exact SpreadNeighborTraceForm.transition h (b.allOpen.wk.impE hl) (a.allOpen.wk.impE hl)

theorem transition (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] code D p i f x ≐ code D p i f x')
    (h : Γ ⊢[PRAAx] inverse F G N) (g : Γ ⊢[PRAAx] inverse H K N)
    (a : Γ ⊢[PRAAx] realizes D T p i f M N x y t F G)
    (b : Γ ⊢[PRAAx] realizes D T p i f M N x' y u H K) :
    Γ ⊢[PRAAx] isometry T M N t u (rightMap K F N N N) (rightMap G H N N N) :=
  .andI (SpreadNeighborIntegral.transition hp e a.andE₁ b.andE₂.andE₁)
    (.andI (SpreadNeighborIntegral.transition hp e.eqSymm b.andE₁ a.andE₂.andE₁)
      (.andI (.andI (product h.andE₁ g.andE₂) (product g.andE₁ h.andE₂))
        (relative g.andE₂ a.andE₂.andE₂ b.andE₂.andE₂)))

#print axioms transition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLattice
