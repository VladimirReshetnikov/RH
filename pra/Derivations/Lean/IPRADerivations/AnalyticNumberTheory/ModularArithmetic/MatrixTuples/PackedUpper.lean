import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransposePrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidateLaws

/-! # The two outputs coming from the free upper component

In an intertwining equation S F + X V = F B the free matrix F is
stored transposed in the first m candidate columns. The parameter y
is reserved for the lower component. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d j a B z : PTm n} {T : PTm 2}

def upperArgs (p m d S B y : PTm n) :=
  pairT (pairT (shape p m d) (pairT S B)) y

def upperLeft : PTm 2 :=
  let a := fstT (sndT (var 1))
  let p := fstT (fstT a)
  let m := fstT (sndT (fstT a))
  let d := sndT (sndT (fstT a))
  mul p m m d (fstT (sndT a)) (transpose p d m (var 0))

def upperRight : PTm 2 :=
  let a := fstT (sndT (var 1))
  let p := fstT (fstT a)
  let m := fstT (sndT (fstT a))
  let d := sndT (sndT (fstT a))
  mul p m d d (transpose p d m (var 0)) (sndT (sndT a))

def commutesWith (T : PTm 2) (p d B z : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (pw (Syn.shift p) (Syn.shift d)) ⟶
    mul (Syn.shift p) (Syn.shift d) (Syn.shift d) (Syn.shift d)
      (inst2 T (var 0) (Syn.shift z)) (Syn.shift B) ≐
    mul (Syn.shift p) (Syn.shift d) (Syn.shift d) (Syn.shift d)
      (Syn.shift B) (inst2 T (var 0) (Syn.shift z)))

ipra_subst upperArgs [subst_shape]
ipra_subst commutesWith [Syn.shift_subst,Syn.subst_shift,subst_mul,subst_inst2]

theorem upperLeft_at (p m d S B y j i : PTm n) :
    Γ ⊢[PRAAx] inst2 upperLeft i (pairT j (upperArgs p m d S B y)) ≐
      mul p m m d S (transpose p d m i) := by
  unfold upperArgs shape
  ipra_eval [upperLeft,subst_mul,subst_transpose]

theorem upperRight_at (p m d S B y j i : PTm n) :
    Γ ⊢[PRAAx] inst2 upperRight i (pairT j (upperArgs p m d S B y)) ≐
      mul p m d d (transpose p d m i) B := by
  unfold upperArgs shape
  ipra_eval [upperRight,subst_mul,subst_transpose]

theorem commutesWith_at (h : Γ ⊢[PRAAx] commutesWith T p d B z)
    (ha : Γ ⊢[PRAAx] le one a) (hs : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] mul p d d d (inst2 T a z) B ≐ mul p d d d B (inst2 T a z) := by
  unfold commutesWith at h
  ipra_elim h at a with [ha,hs] using [subst_mul,subst_inst2]

theorem upperRight_bounded (m d S B y j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] boundedOutputs upperRight p m d j (upperArgs p m d S B y) := by
  unfold boundedOutputs
  ipra_enter [_hi] with [hp] using [subst_inst2,subst_upperArgs,subst_size,subst_candidates]
  exact lt_congr (upperRight_at _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ hp)

#print axioms upperLeft_at
#print axioms upperRight_at
#print axioms upperRight_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
