import IPRADerivations.Combinatorics.WeightedTests.MatrixLineFilter

/-! # Guard a list of candidate ranks by the first-line test

Reduce each candidate modulo the group size. If any slot fails, return
rank zero instead. The list may contain duplicates and never needs to be
compacted, so every passing entry keeps its original position. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots.LineFilter

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {inv A L : PTm 2} {q d f u z g j i x G R : PTm n}

def data (q d f u z G x : PTm n) :=
  pairT (pairT (pairT q d) (pairT f u)) (pairT (pairT z G) x)

private def candidate (L : PTm 2) (i x G : PTm n) := rem (inst2 L i x) G

private def choose (inv A : PTm 2) (q d f u z g : PTm n) :=
  passes inv A q d f u z g * g

ipra_subst data
ipra_subst candidate [rem,subst_inst2]
ipra_subst choose [subst_passes]

def guarded (inv A L : PTm 2) : PTm 2 :=
  let qd := fstT (fstT (var 1))
  let fu := sndT (fstT (var 1))
  let zG := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  let g := candidate L (var 0) x (sndT zG)
  choose inv A (fstT qd) (sndT qd) (fstT fu) (sndT fu) (fstT zG) g

theorem guarded_at (inv A L : PTm 2) (q d f u z G x i : PTm n) :
    let g := rem (inst2 L i x) G
    Γ ⊢[PRAAx] inst2 (guarded inv A L) i (data q d f u z G x) ≐ passes inv A q d f u z g * g := by
  intro g
  change Γ ⊢[PRAAx] _ ≐ choose inv A q d f u z (candidate L i x G)
  ipra_eval [guarded,data,subst_candidate,subst_choose]

theorem guarded_keeps (L : PTm 2) (i x G : PTm n)
    (h : Γ ⊢[PRAAx] tests inv A q d f u z (rem (inst2 L i x) G)) :
    Γ ⊢[PRAAx] inst2 (guarded inv A L) i (data q d f u z G x) ≐ rem (inst2 L i x) G :=
  (guarded_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((congrMul (passes_of_tests h) (.eqRefl _)).eqTrans (one_mul _))

theorem load_keeps (L : PTm 2) (i x R : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] tests inv A q d f u z (rem (inst2 L i x) G)) :
    Γ ⊢[PRAAx] inst2 (Listing.load (guarded inv A L)) i
      (Listing.data R G (data q d f u z G x)) ≐ rem (inst2 L i x) G :=
  (Listing.load_at _ _ _ _ _).eqTrans
    ((congrAp2 remF (guarded_keeps L i x G h) (.eqRefl _)).eqTrans
      (Division.rem_idempotent (Common.pos_of_one_le hG)))

theorem hit_of_tests (L : PTm 2) (x : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (hi : Γ ⊢[PRAAx] lt i R) (e : Γ ⊢[PRAAx] rem (inst2 L i x) G ≐ g)
    (h : Γ ⊢[PRAAx] tests inv A q d f u z g) :
    Γ ⊢[PRAAx] Listing.hit (guarded inv A L) g (Listing.data R G (data q d f u z G x)) ≐ one := by
  ipra_rw [e.eqSymm] at h using [subst_tests]
  exact Listing.hit_of_eq hi ((load_keeps L i x R hG h).eqTrans e)

theorem guarded_line (L : PTm 2) (i x R : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (hj : Γ ⊢[PRAAx] lt j f)
    (safe : Γ ⊢[PRAAx] inverseLine inv A q d u j (space q d z) zero) :
    Γ ⊢[PRAAx] inverseLine inv A q d u j (space q d z)
      (inst2 (Listing.load (guarded inv A L)) i (Listing.data R G (data q d f u z G x))) := by
  have e := (Listing.load_at (Γ := Γ) (guarded inv A L) i R G (data q d f u z G x)).eqTrans
    (congrAp2 remF (guarded_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl G))
  ipra_rcases passes_cases inv A q d f u z (rem (inst2 L i x) G) as off | on
    with [hG,hj,safe,e]
  · ipra_rw [e,off,zero_mul,rem_zero] using [subst_inverseLine,rem]
    exact safe
  · ipra_rw [e,on,one_mul,Division.rem_idempotent (Common.pos_of_one_le hG)]
      using [subst_inverseLine,rem]
    exact inverse_of_pass on hj

theorem guarded_lines (L : PTm 2) (x R : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (hj : Γ ⊢[PRAAx] lt j f)
    (safe : Γ ⊢[PRAAx] inverseLine inv A q d u j (space q d z) zero) :
    Γ ⊢[PRAAx] inverseLines inv A (guarded inv A L) q d u j z R G (data q d f u z G x) := by
  unfold inverseLines
  ipra_enter [_hi] with [hG,hj,safe] using [subst_inverseLine,subst_space,subst_inst2,Listing.subst_data,subst_data]
  exact guarded_line L _ _ _ hG hj safe

#print axioms guarded_keeps
#print axioms hit_of_tests
#print axioms guarded_lines

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots.LineFilter
