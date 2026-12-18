import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovCompanion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomGenerators

/-! # A single separating row suffices to split a new intertwiner

Stacking its first d iterates retains every earlier zero test.
On the new map the product is a scalar matrix, so a single left
inverse of that scalar converts the entire stack to a splitting map. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d T B L u k w z V j : PTm n} {S U : PTm 2}

def killsRows (U : PTm 2) (p d t k w u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ pullRow (Syn.shift p) (Syn.shift t) (Syn.shift d)
    (inst2 U (var 0) (Syn.shift w)) (Syn.shift u) ≐ zero)

def separatingRow (U : PTm 2) (p d t k w V u : PTm n) :=
  lt u (pw p t) ⋏ killsRows U p d t k w u ⋏ neg (pullRow p t d V u ≐ zero)

def normalizedOrbit (p d t T L u : PTm n) := mul p d d t L (krylov p d t T u)

ipra_subst killsRows [Syn.shift_subst,Syn.subst_shift,subst_pullRow,subst_inst2]
ipra_subst separatingRow [subst_killsRows,subst_pullRow]
ipra_subst normalizedOrbit [subst_mul,subst_krylov]

theorem killsRows_at (h : Γ ⊢[PRAAx] killsRows U p d t k w u) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] pullRow p t d (inst2 U j w) u ≐ zero := by
  unfold killsRows at h
  ipra_elim h at j with [hj] using [subst_pullRow,subst_inst2]

theorem normalizedOrbit_kills (L : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hu : Γ ⊢[PRAAx] lt u (pw p t)) (hg : Γ ⊢[PRAAx] homGenerators U p d t k T B w)
    (h : Γ ⊢[PRAAx] killsRows U p d t k w u) :
    Γ ⊢[PRAAx] killsEarlier U p d t k w (normalizedOrbit p d t T L u) := by
  unfold killsEarlier
  ipra_enter [hj] with [hp,hu,hg,h] using
    [subst_normalizedOrbit,subst_mul,subst_inst2,subst_homGenerators,subst_killsRows]
  exact (mul_assoc _ _ _ _ _ _ _ hp).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (krylov_mul_zero _ hp hu (homGenerators_at hg hj)
      (killsRows_at h hj))).eqTrans (mul_zero _ _ _ _ hp))

theorem normalizedOrbit_left_inverse (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z) (hu : Γ ⊢[PRAAx] lt u (pw p t))
    (hv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B)
    (hl : Γ ⊢[PRAAx] mul p d d d L (inst2 S (pullRow p t d V u) z) ≐ unit p d) :
    Γ ⊢[PRAAx] mul p d t d (normalizedOrbit p d t T L u) V ≐ unit p d :=
  (mul_assoc _ _ _ _ _ _ _ hp).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (krylov_mul_scalar hp hc hu hv)).eqTrans hl)

theorem normalizedOrbit_split (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (hu : Γ ⊢[PRAAx] lt u (pw p t)) (hg : Γ ⊢[PRAAx] homGenerators U p d t k T B w)
    (h : Γ ⊢[PRAAx] killsRows U p d t k w u)
    (hv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B)
    (hl : Γ ⊢[PRAAx] mul p d d d L (inst2 S (pullRow p t d V u) z) ≐ unit p d) :
    Γ ⊢[PRAAx] killsEarlier U p d t k w (normalizedOrbit p d t T L u) ⋏
      mul p d t d (normalizedOrbit p d t T L u) V ≐ unit p d :=
  .andI (normalizedOrbit_kills _ hp hu hg h) (normalizedOrbit_left_inverse hp hc hu hv hl)

#print axioms normalizedOrbit_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
