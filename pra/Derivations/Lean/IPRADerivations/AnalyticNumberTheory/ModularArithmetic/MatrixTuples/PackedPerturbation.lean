import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProductAdd
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAssociativity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnits

/-! # Perturbing an upper-right block by Z R

Multiplying X + Z R by a matrix V fixes X V if R V vanishes and
gives X V + Z if R V is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (padd_comm padd_assoc padd_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t d k V R Z X : PTm n}

theorem add_eq (p m k : PTm n) {A B C D : PTm n} (e : Γ ⊢[PRAAx] A ≐ C) (f : Γ ⊢[PRAAx] B ≐ D) :
    Γ ⊢[PRAAx] add p m k A B ≐ add p m k C D :=
  Algebra.WordTranslations.add_congr p (k*m) e f

theorem mul_eq (p m l k : PTm n) {A B C D : PTm n} (e : Γ ⊢[PRAAx] A ≐ C) (f : Γ ⊢[PRAAx] B ≐ D) :
    Γ ⊢[PRAAx] mul p m l k A B ≐ mul p m l k C D := by
  ipra_rw [e,f] using [subst_mul]

theorem add_comm (m k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] add p m k A B ≐ add p m k B A := padd_comm p (k*m) hp A B

theorem add_assoc (m k A B C : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] add p m k (add p m k A B) C ≐ add p m k A (add p m k B C) :=
  padd_assoc p (k*m) hp A B C

theorem add_zero (hp : Γ ⊢[PRAAx] le one p) (hX : Γ ⊢[PRAAx] lt X (size p m k)) :
    Γ ⊢[PRAAx] add p m k X zero ≐ X :=
  padd_zero_right p (k*m) hp (lt_congr (.eqRefl _) (size_eq _ _ _) hX)

def perturb (p m d t X Z R : PTm n) := add p m t X (mul p m d t Z R)

ipra_subst perturb [subst_add,subst_mul]

theorem perturb_lt (m d t X Z R : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (perturb p m d t X Z R) (size p m t) := add_lt _ _ _ _ hp

theorem perturb_mul (m d t k X Z R V : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m t k (perturb p m d t X Z R) V ≐
      add p m k (mul p m t k X V) (mul p m d k Z (mul p d t k R V)) :=
  (add_mul m t k X (mul p m d t Z R) V hp).eqTrans
    (add_eq p m k (.eqRefl _) (mul_assoc m d t k Z R V hp))

theorem perturb_fixed (m X Z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] mul p d t k R V ≐ zero) :
    Γ ⊢[PRAAx] mul p m t k (perturb p m d t X Z R) V ≐ mul p m t k X V := by
  refine (perturb_mul _ _ _ _ _ _ _ _ hp).eqTrans ?_
  exact (add_eq p m k (.eqRefl _) ((mul_eq p m d k (.eqRefl Z) h).eqTrans
    (mul_zero m d k Z hp))).eqTrans (add_zero hp (mul_lt m t k X V hp))

theorem perturb_shift (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hz : Γ ⊢[PRAAx] lt Z (size p m d))
    (h : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d) :
    Γ ⊢[PRAAx] mul p m t d (perturb p m d t X Z R) V ≐ add p m d (mul p m t d X V) Z := by
  refine (perturb_mul _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans ?_
  exact add_eq p m d (.eqRefl _) ((mul_eq p m d d (.eqRefl Z) h).eqTrans (mul_unit hp hz))

#print axioms perturb_fixed
#print axioms perturb_shift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
