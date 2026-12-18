import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomZero

/-! # Testing the support of maps out of a representation

Test against every target W up to a fixed dimension. If there are
no nonzero maps from C to W, require that there are none from T to W.
The source dimension may vary while the target bound stays fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_intro all_elim all_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t d T C m W : PTm n}

private def impliesOne (a b : PTm n) := eqb (eqb a one * b) (eqb a one)
ipra_subst impliesOne [subst_eqb]

private def atTarget : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let p := fstT (fstT a)
  let t := sndT (fstT a)
  let d := fstT (sndT a)
  let m := sndT (sndT a)
  impliesOne (homCount p m d (var 0) (sndT b)) (homCount p m t (var 0) (fstT b))

def testTargets (p t d T C m : PTm n) :=
  allB atTarget (size p m m) (dims p t d m (pairT T C))

private def atDimension : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  testTargets (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b) (sndT b) (var 0)

def homSupport (p N t d T C : PTm n) :=
  allB atDimension (succ N) (homData p t d T C)

ipra_subst testTargets [allB,subst_size,subst_dims]
ipra_subst homSupport [allB,subst_homData]

private theorem target_at (p t d T C m W : PTm n) :
    Γ ⊢[PRAAx] inst2 atTarget W (dims p t d m (pairT T C)) ≐
      impliesOne (homCount p m d W C) (homCount p m t W T) := by
  unfold dims
  ipra_eval [atTarget,subst_impliesOne,subst_homCount]

private theorem dimension_at (p t d T C m : PTm n) :
    Γ ⊢[PRAAx] inst2 atDimension m (homData p t d T C) ≐ testTargets p t d T C m := by
  unfold homData shape
  ipra_eval [atDimension,subst_testTargets]

theorem homSupport_cases (p N t d T C : PTm n) :
    Γ ⊢[PRAAx] (homSupport p N t d T C ≐ zero) ⋎ (homSupport p N t d T C ≐ one) :=
  all_cases _ _ _

theorem testTargets_at (h : Γ ⊢[PRAAx] testTargets p t d T C m ≐ one)
    (hw : Γ ⊢[PRAAx] lt W (size p m m)) (e : Γ ⊢[PRAAx] homCount p m d W C ≐ one) :
    Γ ⊢[PRAAx] homCount p m t W T ≐ one := by
  have a := all_elim atTarget h hw
  ipra_rw [target_at] at a using [subst_impliesOne]
  have b := eq_of_eqb_ne a
  ipra_rw [eqb_of_eq e,one_mul] at b
  exact b

theorem testTargets_intro (h : Γ ⊢[PRAAx] Fm.all
    (lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift m)) ⟶
      homCount (Syn.shift p) (Syn.shift m) (Syn.shift d) (var 0) (Syn.shift C) ≐ one ⟶
      homCount (Syn.shift p) (Syn.shift m) (Syn.shift t) (var 0) (Syn.shift T) ≐ one)) :
    Γ ⊢[PRAAx] testTargets p t d T C m ≐ one := by
  refine all_intro _ ?_
  ipra_enter [hw] using [subst_size,subst_dims]
  ipra_rw [target_at] using [subst_impliesOne]
  ipra_scope W sh Δ shifting [p,m,d,C]
  have a := h.allOpen.wk.impE hw
  unfold impliesOne
  ipra_cases (eq_or_ne (homCount p' m' d' W C') one) as [eq,ne] with [a]
  · ipra_rw [a.impE eq,Common.mul_one_right,eqb_of_eq (.eqRefl _)]
    exact .impI (one_ne_zero _ .hyp0)
  ipra_rw [eqb_of_ne ne,zero_mul,eqb_of_eq (.eqRefl _)]
  exact .impI (one_ne_zero _ .hyp0)

theorem homSupport_dimension (h : Γ ⊢[PRAAx] homSupport p N t d T C ≐ one)
    (hm : Γ ⊢[PRAAx] le m N) : Γ ⊢[PRAAx] testTargets p t d T C m ≐ one := by
  have a := all_elim atDimension h (Order.lt_succ_of_le hm)
  exact .orE (all_cases _ _ _) (.botE _ (a.wk.impE ((dimension_at _ _ _ _ _ _).eqTrans .hyp0))) .hyp0

theorem homSupport_at (h : Γ ⊢[PRAAx] homSupport p N t d T C ≐ one)
    (hm : Γ ⊢[PRAAx] le m N) (hw : Γ ⊢[PRAAx] lt W (size p m m))
    (e : Γ ⊢[PRAAx] homCount p m d W C ≐ one) :
    Γ ⊢[PRAAx] homCount p m t W T ≐ one :=
  testTargets_at (homSupport_dimension h hm) hw e

theorem homSupport_intro (h : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift N) ⟶
    testTargets (Syn.shift p) (Syn.shift t) (Syn.shift d) (Syn.shift T) (Syn.shift C) (var 0) ≐ one)) :
    Γ ⊢[PRAAx] homSupport p N t d T C ≐ one := by
  refine all_intro _ ?_
  ipra_enter [hm] using [subst_homData]
  have e := h.allOpen.wk.impE (Order.le_of_lt_succ hm)
  exact .impI (one_ne_zero _ (((dimension_at _ _ _ _ _ _).eqTrans e.wk).eqSymm.eqTrans .hyp0))

theorem homSupport_nontrivial (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] homSupport p N t d T C ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hn : Γ ⊢[PRAAx] le t N) (ha : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] lt one (homCount p t d T C) := by
  have b := homCount_positive t d T C (le_trans Common.one_le_two hp)
  ipra_cases (lt_or_le one (homCount p t d T C)) as [ok,no] with [hp,h,ht,hn,ha,b]
  · exact ok
  have a := homSupport_at h hn ha (le_antisymm no b)
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) a (homCount_self hp ht ha))

#print axioms homSupport_intro
#print axioms homSupport_nontrivial

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
