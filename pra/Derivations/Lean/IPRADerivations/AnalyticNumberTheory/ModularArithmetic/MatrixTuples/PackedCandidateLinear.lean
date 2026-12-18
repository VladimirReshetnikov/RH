import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidates

/-! # Additive and affine functions on the candidate interval

For a linear part U and a translate V, the law is V(i+a) = U(i)+V(a).
It applies to linear functions by taking V = U. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d k j y i a E : PTm n} {U V : PTm 2}

def affineAt (U V : PTm 2) (p m d k j y a : PTm n) :=
  Fm.all (lt (var 0) (candidates (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift j)) ⟶
    inst2 V (add (Syn.shift p) (Syn.shift d) (Syn.shift m + Syn.shift j) (var 0) (Syn.shift a))
        (pairT (Syn.shift j) (Syn.shift y)) ≐
      add (Syn.shift p) (Syn.shift k) (Syn.shift d)
        (inst2 U (var 0) (pairT (Syn.shift j) (Syn.shift y)))
        (inst2 V (Syn.shift a) (pairT (Syn.shift j) (Syn.shift y))))

def affine (U V : PTm 2) (p m d k j y : PTm n) :=
  Fm.all (lt (var 0) (candidates (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift j)) ⟶
    affineAt U V (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift k)
      (Syn.shift j) (Syn.shift y) (var 0))

def offset (U V : PTm 2) (p m d k j y E : PTm n) :=
  Fm.all (lt (var 0) (candidates (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift j)) ⟶
    inst2 V (var 0) (pairT (Syn.shift j) (Syn.shift y)) ≐
      add (Syn.shift p) (Syn.shift k) (Syn.shift d)
        (inst2 U (var 0) (pairT (Syn.shift j) (Syn.shift y))) (Syn.shift E))

ipra_subst affineAt [Syn.shift_subst,Syn.subst_shift,subst_candidates,subst_inst2,subst_add]
ipra_subst affine [Syn.shift_subst,Syn.subst_shift,subst_candidates,subst_affineAt]
ipra_subst offset [Syn.shift_subst,Syn.subst_shift,subst_candidates,subst_inst2,subst_add]

theorem affine_at (h : Γ ⊢[PRAAx] affine U V p m d k j y)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) (ha : Γ ⊢[PRAAx] lt a (candidates p m d j)) :
    Γ ⊢[PRAAx] inst2 V (add p d (m+j) i a) (pairT j y) ≐
      add p k d (inst2 U i (pairT j y)) (inst2 V a (pairT j y)) := by
  have e : Γ ⊢[PRAAx] affineAt U V p m d k j y a := by
    unfold affine at h
    ipra_elim h at a with [ha] using [subst_affineAt,subst_candidates]
  unfold affineAt at e
  ipra_elim e at i with [hi] using [subst_inst2,subst_add,subst_candidates]

theorem offset_at (h : Γ ⊢[PRAAx] offset U V p m d k j y E)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] inst2 V i (pairT j y) ≐ add p k d (inst2 U i (pairT j y)) E := by
  unfold offset at h
  ipra_elim h at i with [hi] using [subst_inst2,subst_add,subst_candidates]

theorem add_candidate_lt (i a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (add p d (m+j) i a) (candidates p m d j) :=
  lt_congr (.eqRefl _) (candidates_eq _ _ _ _).eqSymm (add_lt _ _ _ _ hp)

theorem affine_of_offset (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] affine U U p m d k j y)
    (e : Γ ⊢[PRAAx] offset U V p m d k j y E) :
    Γ ⊢[PRAAx] affine U V p m d k j y := by
  unfold affine affineAt
  ipra_enter [ha,hi] with [hp,h,e] using [subst_candidates,subst_inst2,subst_add,subst_affine,subst_offset]
  refine (offset_at e (add_candidate_lt _ _ hp)).eqTrans ((add_eq _ _ _ (affine_at h hi ha) (.eqRefl _)).eqTrans ?_)
  exact (add_assoc _ _ _ _ _ hp).eqTrans (add_eq _ _ _ (.eqRefl _) (offset_at e ha).eqSymm)

theorem affine_difference (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] affine U V p m d k j y)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) (ha : Γ ⊢[PRAAx] lt a (candidates p m d j)) :
    Γ ⊢[PRAAx] inst2 V i (pairT j y) ≐
      add p k d (inst2 U (sub p d (m+j) i a) (pairT j y)) (inst2 V a (pairT j y)) := by
  have e := (add_comm d (m+j) (sub p d (m+j) i a) a hp).eqTrans
    (add_sub_left a hp (candidate_lt hi))
  exact (congrInst2 V e.eqSymm (.eqRefl _)).eqTrans (affine_at h (translate_lt a hp) ha)

#print axioms affine_of_offset
#print axioms affine_difference

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
