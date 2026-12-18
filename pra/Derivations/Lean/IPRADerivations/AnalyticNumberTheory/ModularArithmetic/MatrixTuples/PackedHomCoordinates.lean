import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidatePair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangular

/-! # Coordinates on the lower intertwiner space

A list of generators U and a scalar program S give a map from k
coefficient words to t by d matrices. The hypotheses below say that
its image consists of the solutions of T V = V B and that E recovers
their coordinates. The free upper matrix is then unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d t k T B w z y i a V : PTm n}
variable {U S E : PTm 2}

def parametrizesHom (U S E : PTm 2) (p d t k T B w z y : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift d) (Syn.shift k)) ⟶
    let V := lower U S (Syn.shift p) zero (Syn.shift d) (Syn.shift t) (Syn.shift k)
      (var 0) (Syn.shift w) (Syn.shift z)
    (mul (Syn.shift p) (Syn.shift t) (Syn.shift t) (Syn.shift d) (Syn.shift T) V ≐
      mul (Syn.shift p) (Syn.shift t) (Syn.shift d) (Syn.shift d) V (Syn.shift B)) ⋏
    inst2 E V (Syn.shift y) ≐ var 0)

def spansHom (U S E : PTm 2) (p d t k T B w z y : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift t) (Syn.shift d)) ⟶
    (mul (Syn.shift p) (Syn.shift t) (Syn.shift t) (Syn.shift d) (Syn.shift T) (var 0) ≐
      mul (Syn.shift p) (Syn.shift t) (Syn.shift d) (Syn.shift d) (var 0) (Syn.shift B)) ⟶
    let a := inst2 E (var 0) (Syn.shift y)
    lt a (size (Syn.shift p) (Syn.shift d) (Syn.shift k)) ⋏
    lower U S (Syn.shift p) zero (Syn.shift d) (Syn.shift t) (Syn.shift k)
      a (Syn.shift w) (Syn.shift z) ≐ var 0)

def homCoordinates (U S E : PTm 2) (p d t k T B w z y : PTm n) :=
  parametrizesHom U S E p d t k T B w z y ⋏ spansHom U S E p d t k T B w z y

ipra_subst parametrizesHom [Syn.shift_subst,Syn.subst_shift,subst_size,subst_lower,subst_mul,subst_inst2]
ipra_subst spansHom [Syn.shift_subst,Syn.subst_shift,subst_size,subst_lower,subst_mul,subst_inst2]
ipra_subst homCoordinates [subst_parametrizesHom,subst_spansHom]

theorem parametrizesHom_at (h : Γ ⊢[PRAAx] parametrizesHom U S E p d t k T B w z y)
    (ha : Γ ⊢[PRAAx] lt a (size p d k)) :
    let L := lower U S p zero d t k a w z
    Γ ⊢[PRAAx] (mul p t t d T L ≐ mul p t d d L B) ⋏ inst2 E L y ≐ a := by
  unfold parametrizesHom at h
  ipra_elim h at a with [ha] using [subst_size,subst_lower,subst_mul,subst_inst2]

theorem spansHom_at (h : Γ ⊢[PRAAx] spansHom U S E p d t k T B w z y)
    (hv : Γ ⊢[PRAAx] lt V (size p t d)) (e : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    Γ ⊢[PRAAx] lt (inst2 E V y) (size p d k) ⋏ lower U S p zero d t k (inst2 E V y) w z ≐ V := by
  unfold spansHom at h
  ipra_elim h at V with [hv,e] using [subst_size,subst_lower,subst_mul,subst_inst2]

theorem parametrizes_candidate (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] parametrizesHom U S E p d t k T B w z y)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d k)) :
    let L := lower U S p m d t k i w z
    Γ ⊢[PRAAx] (mul p t t d T L ≐ mul p t d d L B) ⋏ inst2 E L y ≐ coefficients p m d i := by
  have e := lower_coefficients U S m d t k i w z hp
  have a := parametrizesHom_at h (coefficients_lt hp hi)
  exact .andI ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans
    (a.andE₁.eqTrans (mul_eq _ _ _ _ e (.eqRefl _)).eqSymm))
    ((congrInst2 _ e (.eqRefl _)).eqTrans a.andE₂)

theorem lower_pair (U S : PTm 2) (m d t k F a w z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lower U S p m d t k (candidatePair p m d F a) w z ≐ lower U S p zero d t k a w z := by
  refine (lower_coefficients _ _ _ _ _ _ _ _ _ hp).eqTrans ?_
  ipra_rw [coefficients_pair m d F a hp] using [subst_lower]

#print axioms parametrizes_candidate
#print axioms spansHom_at
#print axioms lower_pair

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
