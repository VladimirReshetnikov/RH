import IPRADerivations.Core.Gcd
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Foundations.FilteredImageBound
import IPRADerivations.Foundations.FiniteLargestFiber

/-! # Divisibility from injections between fibers

A labeling of an interval has equally many entries at each label if
each ordered pair of fibers admits an injection. The map parameter
may depend on both labels. Only its action on the source fiber matters.
The count identity also holds for an empty label range. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Combinatorics.UniformFiberCardinality

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedInverse (boundedInto)
open FilteredEnumeration (rank boundedKeys distinctKeys distinctFrom mapsInto rank_le_of_injection)
open FiniteFiberGrouping (nonzero_of_one equality_of_nonzero_eqb sg_eqb)
open FiniteLargestFiber (count count_at class_body_at class_counts_total subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {f g : PTm 2} {M R x i j u k l : PTm n}

def mapsFiber (f g : PTm 2) (M x i j u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ inst2 f (var 0) (Syn.shift x) ≐ Syn.shift i ⟶
    let v := inst2 g (var 0) (Syn.shift u)
    lt v (Syn.shift M) ⋏ inst2 f v (Syn.shift x) ≐ Syn.shift j)

def separatesFrom (f g : PTm 2) (M x i u k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ inst2 f (var 0) (Syn.shift x) ≐ Syn.shift i ⟶
    inst2 g (Syn.shift k) (Syn.shift u) ≐ inst2 g (var 0) (Syn.shift u) ⟶
    Syn.shift k ≐ var 0)

def injects (f g : PTm 2) (M x i j u : PTm n) :=
  mapsFiber f g M x i j u ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶ inst2 f (var 0) (Syn.shift x) ≐ Syn.shift i ⟶
      separatesFrom f g (Syn.shift M) (Syn.shift x) (Syn.shift i) (Syn.shift u) (var 0))

def hasInjection (f g : PTm 2) (M x i j : PTm n) :=
  Fm.ex (injects f g (Syn.shift M) (Syn.shift x) (Syn.shift i) (Syn.shift j) (var 0))

def allTargets (f g : PTm 2) (M R x i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    hasInjection f g (Syn.shift M) (Syn.shift x) (Syn.shift i) (var 0))

def allPairs (f g : PTm 2) (M R x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    allTargets f g (Syn.shift M) (Syn.shift R) (Syn.shift x) (var 0))

ipra_subst [mapsFiber, separatesFrom] [subst_inst2]
ipra_subst injects [subst_inst2,subst_mapsFiber,subst_separatesFrom]
ipra_subst hasInjection [Fm.subst_ex,subst_injects]
ipra_subst allTargets [subst_hasInjection]
ipra_subst allPairs [subst_allTargets]

theorem hasInjection_of_injects (h : Γ ⊢[PRAAx] injects f g M x i j u) :
    Γ ⊢[PRAAx] hasInjection f g M x i j := by
  refine .exI u ?_
  simpa only [subst_injects,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h

theorem maps_at (h : Γ ⊢[PRAAx] injects f g M x i j u)
    (hk : Γ ⊢[PRAAx] lt k M) (a : Γ ⊢[PRAAx] inst2 f k x ≐ i) :
    Γ ⊢[PRAAx] lt (inst2 g k u) M ⋏ inst2 f (inst2 g k u) x ≐ j := by
  ipra_elim h.andE₁ at k with [hk,a] using [mapsFiber,subst_inst2]

theorem injective_at (h : Γ ⊢[PRAAx] injects f g M x i j u)
    (hk : Γ ⊢[PRAAx] lt k M) (a : Γ ⊢[PRAAx] inst2 f k x ≐ i)
    (hl : Γ ⊢[PRAAx] lt l M) (b : Γ ⊢[PRAAx] inst2 f l x ≐ i)
    (e : Γ ⊢[PRAAx] inst2 g k u ≐ inst2 g l u) : Γ ⊢[PRAAx] k ≐ l := by
  ipra_elim h.andE₂ at k with [hk,a] using [subst_separatesFrom,subst_inst2]
    at l with [hl,b,e] using [separatesFrom,subst_inst2]

theorem allPairs_at (maps : Γ ⊢[PRAAx] allPairs f g M R x)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] hasInjection f g M x i j := by
  ipra_elim maps at i with [hi] using [allPairs,subst_allTargets]
    at j with [hj] using [allTargets,subst_hasInjection]

private def params (x u i j : PTm n) := pairT (pairT x u) (pairT i j)

private def sourceTest (f : PTm 2) : PTm 2 :=
  eqb (inst2 f (var 0) (fstT (fstT (var 1)))) (fstT (sndT (var 1)))

private def targetTest (f : PTm 2) : PTm 2 :=
  eqb (inst2 f (var 0) (fstT (fstT (var 1)))) (sndT (sndT (var 1)))

private def imageKey (g : PTm 2) : PTm 2 :=
  inst2 g (var 0) (sndT (fstT (var 1)))

ipra_subst params [subst_pairT]

private theorem source_at (f : PTm 2) (x u i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (sourceTest f) k (params x u i j) ≐ eqb (inst2 f k x) i := by
  ipra_eval! [sourceTest,params,subst_eqb,subst_inst2]

private theorem target_at (f : PTm 2) (x u i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (targetTest f) k (params x u i j) ≐ eqb (inst2 f k x) j := by
  ipra_eval! [targetTest,params,subst_eqb,subst_inst2]

private theorem image_at (g : PTm 2) (x u i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (imageKey g) k (params x u i j) ≐ inst2 g k u := by
  ipra_eval! [imageKey,params,subst_inst2]

private theorem rank_count {K : PTm 2} {z : PTm n}
    (read : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 K (var 0) (Syn.shift z) ≐ eqb (inst2 f (var 0) (Syn.shift x)) (Syn.shift i))) :
    Γ ⊢[PRAAx] rank K M z ≐ count f M x i := by
  refine Prf.eqTrans ?_ (count_at _ _ _ _).eqSymm
  unfold rank
  apply sum_congr_bounded
  ipra_enter [hk] using [subst_pairT]
  rw [BoundedReflection.inst2_sgB]
  exact (Common.congrSg (read.allOpen.wk.impE hk)).eqTrans
    ((sg_eqb _ _).eqTrans (class_body_at _ _ _ _).eqSymm)

theorem count_le_of_injection (h : Γ ⊢[PRAAx] injects f g M x i j u) :
    Γ ⊢[PRAAx] le (count f M x i) (count f M x j) := by
  have s : Γ ⊢[PRAAx] rank (sourceTest f) M (params x u i j) ≐ count f M x i := by
    apply rank_count
    ipra_enter [_hk] using [subst_params]
    exact source_at _ _ _ _ _ _
  have t : Γ ⊢[PRAAx] rank (targetTest f) M (params x u i j) ≐ count f M x j := by
    apply rank_count
    ipra_enter [_hk] using [subst_params]
    exact target_at _ _ _ _ _ _
  refine le_congr s t (rank_le_of_injection (param := var 0) (key := imageKey g)
    (.eqRefl _) ?_ ?_ ?_)
  · unfold boundedKeys
    ipra_enter [hk,a] with [h] using [subst_injects,subst_params]
    ipra_rw [source_at] at a using [subst_inst2,subst_eqb]
    ipra_rw [image_at] using [subst_inst2]
    exact (maps_at h hk (equality_of_nonzero_eqb a)).andE₁
  · unfold distinctKeys distinctFrom
    ipra_enter [hk,a,hl,b,e] with [h] using [subst_injects,subst_params,subst_inst2]
    ipra_rw [source_at] at a using [subst_inst2,subst_eqb]
    ipra_rw [source_at] at b using [subst_inst2,subst_eqb]
    ipra_rw* [image_at] at e using [subst_inst2]
    exact injective_at h hk (equality_of_nonzero_eqb a) hl (equality_of_nonzero_eqb b) e
  · unfold mapsInto
    ipra_enter [hk,a] with [h] using [subst_injects,subst_params]
    ipra_rw [source_at] at a using [subst_inst2,subst_eqb]
    ipra_rw [target_at,image_at] using [subst_inst2,subst_eqb]
    exact nonzero_of_one (eqb_of_eq (maps_at h hk (equality_of_nonzero_eqb a)).andE₂)

theorem count_le_of_hasInjection (h : Γ ⊢[PRAAx] hasInjection f g M x i j) :
    Γ ⊢[PRAAx] le (count f M x i) (count f M x j) := by
  unfold hasInjection at h
  ipra_obtain a := h using [subst_count]
  exact count_le_of_injection a

theorem count_eq (maps : Γ ⊢[PRAAx] allPairs f g M R x)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] count f M x i ≐ count f M x j :=
  le_antisymm (count_le_of_hasInjection (allPairs_at maps hi hj))
    (count_le_of_hasInjection (allPairs_at maps hj hi))

theorem size_of_counts (f : PTm 2) (M R x h : PTm n)
    (ran : Γ ⊢[PRAAx] boundedInto f M R x)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      count f (Syn.shift M) (Syn.shift x) (var 0) ≐ Syn.shift h)) :
    Γ ⊢[PRAAx] M ≐ R*h := by
  refine (class_counts_total f M R x ran).eqSymm.eqTrans (SumTactics.sum_const_of _ _ h _ ?_)
  ipra_enter [hi] using [subst_pairT]
  exact same.allOpen.wk.impE hi

theorem dvd_of_counts (f : PTm 2) (M R x h : PTm n)
    (ran : Γ ⊢[PRAAx] boundedInto f M R x)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      count f (Syn.shift M) (Syn.shift x) (var 0) ≐ Syn.shift h)) :
    Γ ⊢[PRAAx] dvd R M :=
  dvd_of_multiple (size_of_counts f M R x h ran same)

theorem dvd_of_injections (f g : PTm 2) (M R x : PTm n)
    (ran : Γ ⊢[PRAAx] boundedInto f M R x)
    (maps : Γ ⊢[PRAAx] allPairs f g M R x) :
    Γ ⊢[PRAAx] dvd R M := by
  refine dvd_of_counts f M R x (count f M x zero) ran ?_
  ipra_enter [hi] with [maps] using [subst_allPairs,subst_count]
  exact count_eq maps hi (lt_of_le_of_lt (zero_le _) hi)

#print axioms hasInjection_of_injects
#print axioms count_le_of_injection
#print axioms count_eq
#print axioms size_of_counts
#print axioms dvd_of_counts
#print axioms dvd_of_injections

end LeanProofs.IPRA.Combinatorics.UniformFiberCardinality
