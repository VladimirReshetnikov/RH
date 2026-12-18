import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCorrection
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Affine permutations of rectangular residue matrices

A two-sided inverse E of D gives mutually inverse reindexings
X ↦ Z + D X and Y ↦ E (Y − Z) for any number of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b D E : PTm n}

def affineLeftData (p b t D E Z : PTm n) :=
  pairT (pairT p (pairT b t)) (pairT Z (pairT D E))

def affineLeft (rev : Bool) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let b := fstT (sndT a)
  let t := sndT (sndT a)
  let z := sndT (var 1)
  let Z := fstT z
  let D := fstT (sndT z)
  let E := sndT (sndT z)
  if rev then mul p b b t E (sub p b t (var 0) Z) else add p b t Z (mul p b b t D (var 0))

ipra_subst affineLeftData

theorem affineLeft_at (p b t D E Z X : PTm n) :
    Γ ⊢[PRAAx] inst2 (affineLeft false) X (affineLeftData p b t D E Z) ≐ add p b t Z (mul p b b t D X) := by
  ipra_eval [affineLeft,affineLeftData,subst_add,subst_mul]

theorem affineLeft_inverse_at (p b t D E Z X : PTm n) :
    Γ ⊢[PRAAx] inst2 (affineLeft true) X (affineLeftData p b t D E Z) ≐ mul p b b t E (sub p b t X Z) := by
  ipra_eval [affineLeft,affineLeftData,subst_sub,subst_mul]

theorem affineLeft_after_inverse {t X : PTm n} (Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (r : Γ ⊢[PRAAx] mul p b b b D E ≐ unit p b) (hx : Γ ⊢[PRAAx] lt X (size p b t)) :
    let u := affineLeftData p b t D E Z
    Γ ⊢[PRAAx] inst2 (affineLeft false) (inst2 (affineLeft true) X u) u ≐ X := by
  have a := le_trans Common.one_le_two hp
  refine (congrInst2 _ (affineLeft_inverse_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (affineLeft_at _ _ _ _ _ _ _).eqTrans ?_
  exact (add_eq _ _ _ (.eqRefl _) (left_restore hp r (sub_lt _ _ _ _ a))).eqTrans (add_sub_left _ a hx)

theorem inverse_after_affineLeft {t X : PTm n} (Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] mul p b b b E D ≐ unit p b) (hx : Γ ⊢[PRAAx] lt X (size p b t)) :
    let u := affineLeftData p b t D E Z
    Γ ⊢[PRAAx] inst2 (affineLeft true) (inst2 (affineLeft false) X u) u ≐ X := by
  have a := le_trans Common.one_le_two hp
  refine (congrInst2 _ (affineLeft_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (affineLeft_inverse_at _ _ _ _ _ _ _).eqTrans ?_
  exact (mul_eq _ _ _ _ (.eqRefl _) (sub_add_left _ a (mul_lt _ _ _ _ _ a))).eqTrans
    (left_restore hp l hx)

theorem affineLeft_permutation (t Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] mul p b b b E D ≐ unit p b)
    (r : Γ ⊢[PRAAx] mul p b b b D E ≐ unit p b) :
    Γ ⊢[PRAAx] permutes (affineLeft false) (affineLeft true) (size p b t) (affineLeftData p b t D E Z) := by
  have a := le_trans Common.one_le_two hp
  apply of_embeddings (M := size p b t)
  · unfold embeds
    ipra_enter [hx] with [hp,a,l] using [subst_size,subst_mul,subst_unit,subst_affineLeftData,subst_inst2]
    exact .andI (lt_congr (affineLeft_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (add_lt _ _ _ _ a))
      (inverse_after_affineLeft _ hp l hx)
  unfold embeds
  ipra_enter [hx] with [hp,a,r] using [subst_size,subst_mul,subst_unit,subst_affineLeftData,subst_inst2]
  exact .andI (lt_congr (affineLeft_inverse_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ a))
    (affineLeft_after_inverse _ hp r hx)

#print axioms affineLeft_at
#print axioms affineLeft_inverse_at
#print axioms affineLeft_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
