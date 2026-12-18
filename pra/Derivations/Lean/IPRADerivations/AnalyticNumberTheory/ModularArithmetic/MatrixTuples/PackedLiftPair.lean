import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomCoordinates

/-! # Assembling a lift and recovering its index -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m d t k T B w z y i F V : PTm n}
variable {U S E : PTm 2}

def assembleLift (U S : PTm 2) (p m d t k i w z : PTm n) :=
  vertical p m t d (transpose p d m i) (lower U S p m d t k i w z)

def indexLift (E : PTm 2) (p m d t A y : PTm n) :=
  candidatePair p m d (upperPart p m t d A) (inst2 E (lowerPart p m t d A) y)

ipra_subst assembleLift [subst_vertical,subst_transpose,subst_lower]
ipra_subst indexLift [subst_candidatePair,subst_upperPart,subst_lowerPart,subst_inst2]

theorem assembleLift_lt (U S : PTm 2) (d k i w z : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] lt (assembleLift U S p m d t k i w z) (size p N d) :=
  vertical_lt _ _ _ hp hn

theorem indexLift_vertical (E : PTm 2) (y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hf : Γ ⊢[PRAAx] lt F (size p m d)) (hv : Γ ⊢[PRAAx] lt V (size p t d)) :
    Γ ⊢[PRAAx] indexLift E p m d t (vertical p m t d F V) y ≐ candidatePair p m d F (inst2 E V y) := by
  unfold indexLift
  ipra_rw [upper_vertical _ _ hp hf,lower_vertical _ _ hp hv] using [subst_candidatePair,subst_inst2]

theorem index_assemble (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] parametrizesHom U S E p d t k T B w z y)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d k)) :
    Γ ⊢[PRAAx] indexLift E p m d t (assembleLift U S p m d t k i w z) y ≐ i := by
  refine (indexLift_vertical _ _ hp (transpose_lt _ _ _ hp) (lower_lt _ _ _ _ _ _ _ _ _ hp)).eqTrans ?_
  exact (congrAdd (congrMul (parametrizes_candidate hp h hi).andE₂ (.eqRefl _)) (.eqRefl _)).eqTrans
    (candidatePair_eta _ _ _ hp)

theorem assemble_pair (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] spansHom U S E p d t k T B w z y)
    (hf : Γ ⊢[PRAAx] lt F (size p m d)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    let i := candidatePair p m d F (inst2 E V y)
    Γ ⊢[PRAAx] lt i (candidates p m d k) ⋏ (transpose p d m i ≐ F) ⋏ lower U S p m d t k i w z ≐ V := by
  have a := spansHom_at h hv e
  exact .andI (candidatePair_lt _ _ hp a.andE₁) (.andI (transpose_pair_upper _ hp hf)
    ((lower_pair _ _ _ _ _ _ _ _ _ _ hp).eqTrans a.andE₂))

theorem assemble_index (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] spansHom U S E p d t k T B w z y)
    (hf : Γ ⊢[PRAAx] lt F (size p m d)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    let i := indexLift E p m d t (vertical p m t d F V) y
    Γ ⊢[PRAAx] lt i (candidates p m d k) ⋏ assembleLift U S p m d t k i w z ≐ vertical p m t d F V := by
  dsimp only
  ipra_rw [indexLift_vertical E y hp hf hv] using [subst_assembleLift]
  have a := assemble_pair hp h hf hv e
  exact .andI a.andE₁ (vertical_eq _ _ _ _ a.andE₂.andE₁ a.andE₂.andE₂)

#print axioms index_assemble
#print axioms assemble_index

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
