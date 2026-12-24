import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelClasses
import IPRADerivations.Combinatorics.FiniteQuotients.UniformFiberCardinality

/-! # Translating one fiber of a coarser labeling into another

Read the coarse label at the least representative of each key class.
A row of the table acts by translating this representative and taking
the class index again. Reflection of key equality gives injectivity
even when the row is not injective on the original interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedClasses (keys rep index subst_rep subst_index rep_spec index_spec
  index_eq related_rep related_of_index)
open BoundedInverse (boundedInto subst_boundedInto bounded_into_at)
open UniformFiberCardinality (injects mapsFiber separatesFrom subst_separatesFrom)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3)
variable {N R x y a i j k l : PTm n}

def rowBound (N x a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    lt (inst3 T (Syn.shift a) (var 0) (Syn.shift x)) (Syn.shift N))

def refinesAt (f : PTm 2) (N x y k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst3 (keys (label T)) (Syn.shift k) (var 0) (Syn.shift (tableData N x)) ≐ zero ⟶
    inst2 f (Syn.shift k) (Syn.shift y) ≐ inst2 f (var 0) (Syn.shift y))

def refines (f : PTm 2) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    refinesAt T f (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))

def sends (f : PTm 2) (N x y a i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift y) ≐ Syn.shift i ⟶
    inst2 f (inst3 T (Syn.shift a) (var 0) (Syn.shift x)) (Syn.shift y) ≐ Syn.shift j)

ipra_subst rowBound [subst_inst3]
ipra_subst refinesAt [subst_inst3,subst_inst2,subst_tableData]
ipra_subst refines [subst_refinesAt]
ipra_subst sends [subst_inst2,subst_inst3]

theorem rowBound_at (ran : Γ ⊢[PRAAx] rowBound T N x a) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] lt (inst3 T a k x) N := by
  ipra_elim ran at k with [hk] using [rowBound,subst_inst3]

theorem refines_at (f : PTm 2) (fine : Γ ⊢[PRAAx] refines T f N x y)
    (hk : Γ ⊢[PRAAx] lt k N) (hl : Γ ⊢[PRAAx] lt l N)
    (same : Γ ⊢[PRAAx] inst3 (keys (label T)) k l (tableData N x) ≐ zero) :
    Γ ⊢[PRAAx] inst2 f k y ≐ inst2 f l y := by
  ipra_elim fine at k with [hk] using [refines,subst_refinesAt]
    at l with [hl,same] using [refinesAt,subst_inst3,subst_inst2,subst_tableData]

theorem sends_at (f : PTm 2) (send : Γ ⊢[PRAAx] sends T f N x y a i j)
    (hk : Γ ⊢[PRAAx] lt k N) (hit : Γ ⊢[PRAAx] inst2 f k y ≐ i) :
    Γ ⊢[PRAAx] inst2 f (inst3 T a k x) y ≐ j := by
  ipra_elim send at k with [hk,hit] using [sends,subst_inst2,subst_inst3]

def fiberData (N x u : PTm n) := pairT (pairT N x) u

ipra_subst fiberData [subst_pairT]

def classLabel (f : PTm 2) : PTm 2 :=
  let N : PTm 2 := fstT (fstT (var 1))
  let x : PTm 2 := sndT (fstT (var 1))
  inst2 f (rep (keys (label T)) N (tableData N x) (var 0)) (sndT (var 1))

def classMove : PTm 2 :=
  let N : PTm 2 := fstT (fstT (var 1))
  let x : PTm 2 := sndT (fstT (var 1))
  let E := keys (label T)
  let z := tableData N x
  index E N z (inst3 T (sndT (var 1)) (rep E N z (var 0)) x)

theorem classLabel_at (f : PTm 2) (N x y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (classLabel T f) k (fiberData N x y) ≐
      inst2 f (rep (keys (label T)) N (tableData N x) k) y := by
  ipra_eval! [classLabel,fiberData,subst_inst2,subst_rep,subst_tableData]

theorem classMove_at (N x a k : PTm n) :
    let E := keys (label T)
    let z := tableData N x
    Γ ⊢[PRAAx] inst2 (classMove T) k (fiberData N x a) ≐
      index E N z (inst3 T a (rep E N z k) x) := by
  intro E z
  unfold z E
  ipra_eval! [classMove,fiberData,subst_index,subst_inst3,subst_rep,subst_tableData]

theorem representative_spec (hk : Γ ⊢[PRAAx] lt k (order T N x)) :
    let E := keys (label T)
    let z := tableData N x
    Γ ⊢[PRAAx] lt (rep E N z k) N ⋏ index E N z (rep E N z k) ≐ k :=
  rep_spec (E := keys (label T)) (N := N) (z := tableData N x) hk

theorem classLabel_bound {f : PTm 2} (N x : PTm n)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y) :
    Γ ⊢[PRAAx] boundedInto (classLabel T f) (order T N x) R (fiberData N x y) := by
  unfold boundedInto
  ipra_enter [hk] with [hf] using [subst_boundedInto,subst_order,subst_fiberData]
  exact lt_congr (classLabel_at T f _ _ _ _).eqSymm (.eqRefl _)
    (bounded_into_at f _ _ _ _ hf (representative_spec T hk).andE₁)

theorem classMove_injective (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a N)
    (ran : Γ ⊢[PRAAx] rowBound T N x a)
    (hk : Γ ⊢[PRAAx] lt k (order T N x)) (hl : Γ ⊢[PRAAx] lt l (order T N x))
    (eq : Γ ⊢[PRAAx] inst2 (classMove T) k (fiberData N x a) ≐
      inst2 (classMove T) l (fiberData N x a)) :
    Γ ⊢[PRAAx] k ≐ l := by
  have P := representative_spec T hk
  have Q := representative_spec T hl
  have same := (classMove_at T N x a k).eqSymm.eqTrans (eq.eqTrans (classMove_at T N x a l))
  have laws := table_laws (Γ := Γ) T N x
  have after := related_of_index laws (rowBound_at T ran P.andE₁) (rowBound_at T ran Q.andE₁) same
  have before := reflects T hN ha P.andE₁ Q.andE₁ after
  exact P.andE₂.eqSymm.eqTrans ((index_eq laws P.andE₁ Q.andE₁ before).eqTrans Q.andE₂)

theorem classMove_maps (f : PTm 2) (ran : Γ ⊢[PRAAx] rowBound T N x a)
    (fine : Γ ⊢[PRAAx] refines T f N x y) (send : Γ ⊢[PRAAx] sends T f N x y a i j)
    (hk : Γ ⊢[PRAAx] lt k (order T N x))
    (hit : Γ ⊢[PRAAx] inst2 (classLabel T f) k (fiberData N x y) ≐ i) :
    let v := inst2 (classMove T) k (fiberData N x a)
    Γ ⊢[PRAAx] lt v (order T N x) ⋏ inst2 (classLabel T f) v (fiberData N x y) ≐ j := by
  intro v
  have p := (representative_spec T hk).andE₁
  have r := rowBound_at T ran p
  have laws := table_laws (Γ := Γ) T N x
  have q := (index_spec laws r).andE₂
  have back := refines_at T f fine r (rep_spec q).andE₁ (related_rep laws r)
  have target := sends_at T f send p ((classLabel_at T f N x y k).eqSymm.eqTrans hit)
  have move := classMove_at (Γ := Γ) T N x a k
  refine .andI (lt_congr move.eqSymm (.eqRefl _) q) ?_
  exact (congrInst2 (classLabel T f) move (.eqRefl _)).eqTrans
    ((classLabel_at T f N x y _).eqTrans (back.eqSymm.eqTrans target))

theorem row_injects (f : PTm 2) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a N)
    (ran : Γ ⊢[PRAAx] rowBound T N x a)
    (fine : Γ ⊢[PRAAx] refines T f N x y) (send : Γ ⊢[PRAAx] sends T f N x y a i j) :
    Γ ⊢[PRAAx] injects (classLabel T f) (classMove T) (order T N x)
      (fiberData N x y) i j (fiberData N x a) := by
  unfold injects
  refine .andI ?_ ?_
  · unfold mapsFiber
    ipra_enter [hk,hit] with [ran,fine,send] using
      [subst_order,subst_fiberData,subst_rowBound,subst_refines,subst_sends,subst_inst2]
    exact classMove_maps T f ran fine send hk hit
  · ipra_enter [hk,_s] with [hN,ha,ran] using
      [subst_order,subst_fiberData,subst_rowBound,subst_separatesFrom,subst_inst2]
    unfold separatesFrom
    ipra_enter [hl,_t,eq] with [hN,ha,ran,hk] using
      [subst_order,subst_fiberData,subst_rowBound,subst_inst2]
    exact classMove_injective T hN ha ran hk hl eq

#print axioms rowBound_at
#print axioms refines_at
#print axioms sends_at
#print axioms classLabel_at
#print axioms classMove_at
#print axioms representative_spec
#print axioms classLabel_bound
#print axioms classMove_injective
#print axioms classMove_maps
#print axioms row_injects

end LeanProofs.IPRA.Combinatorics.TranslationLabels
