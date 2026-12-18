import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSimilarity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits

/-! # Conjugating a packed residue matrix and its Hom tests -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d K L A : PTm n}

def conjugate (p d K L A : PTm n) := mul p d d d (mul p d d d K A) L

ipra_subst conjugate [subst_mul]

theorem conjugate_lt (d K L A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (conjugate p d K L A) (size p d d) := mul_lt _ _ _ _ _ hp

theorem conjugate_mul (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] mul p d d d L K ≐ unit p d) :
    Γ ⊢[PRAAx] mul p d d d (conjugate p d K L A) K ≐ mul p d d d K A :=
  mul_restore hp a (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))

theorem mul_conjugate (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] mul p d d d L K ≐ unit p d) :
    Γ ⊢[PRAAx] mul p d d d L (conjugate p d K L A) ≐ mul p d d d A L := by
  have h := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (.eqRefl _) (mul_assoc _ _ _ _ _ _ _ h)).eqTrans
    (frame_recovers hp a (mul_lt _ _ _ _ _ h))

theorem conjugate_inverse (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] mul p d d d L K ≐ unit p d) (ha : Γ ⊢[PRAAx] lt A (size p d d)) :
    Γ ⊢[PRAAx] conjugate p d L K (conjugate p d K L A) ≐ A :=
  (mul_eq _ _ _ _ (mul_conjugate _ hp a) (.eqRefl _)).eqTrans (mul_restore hp a ha)

theorem conjugate_support (N t C A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] mul p d d d L K ≐ unit p d) (b : Γ ⊢[PRAAx] mul p d d d K L ≐ unit p d) :
    Γ ⊢[PRAAx] homSupport p N d t (conjugate p d K L A) C ≐ homSupport p N d t A C :=
  homSupport_similarity _ _ _ hp b a (mul_conjugate _ hp a).eqSymm (conjugate_mul _ hp a)

theorem conjugate_count (t C A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] lt K (size p d d)) (hl : Γ ⊢[PRAAx] lt L (size p d d))
    (a : Γ ⊢[PRAAx] mul p d d d L K ≐ unit p d) (b : Γ ⊢[PRAAx] mul p d d d K L ≐ unit p d) :
    Γ ⊢[PRAAx] homCount p d t (conjugate p d K L A) C ≐ homCount p d t A C :=
  homCount_similarity _ _ hp hl hk b a (mul_conjugate _ hp a).eqSymm (conjugate_mul _ hp a)

#print axioms conjugate_inverse
#print axioms conjugate_support
#print axioms conjugate_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
