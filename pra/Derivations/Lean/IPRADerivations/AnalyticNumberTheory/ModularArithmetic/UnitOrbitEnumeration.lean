import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitPeriod
import IPRADerivations.Foundations.BoundedEnumeration

/-! # Coordinates on the unit orbits

Filter the unit labels by the fixed points of the cost-minimizing
representative map. A site is recovered from its orbit number and
the offset from the representative. The cost function may be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedEnumeration (listed vb)
open FilteredEnumeration (rank sel)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D a s j : PTm n}

def chosen (f : PTm 2) : PTm 2 := monus one (eqb (address f) (var 0))
def cycleCount (f : PTm 2) (D a x : PTm n) :=
  rank (vb (chosen f)) (phi D) (parameters D a x)
def leader (f : PTm 2) (D a x j : PTm n) :=
  sel (vb (chosen f)) j (phi D) (parameters D a x)
def cycleIndex (f : PTm 2) (D a x s : PTm n) :=
  rank (vb (chosen f)) (rep f D a x s) (parameters D a x)
def offset (f : PTm 2) (D a x s : PTm n) :=
  rem (monus (phi D) (index f D a x s)) (ord a D)

ipra_subst cycleCount [rank,phi,subst_ap2,subst_parameters]
ipra_subst leader [sel,BoundedReflection.wit,phi,subst_ap2,subst_parameters]
ipra_subst cycleIndex [rank,subst_rep,subst_parameters]
ipra_subst index [ApproximateWitness.subst_argmin,phi,subst_args]
ipra_subst offset [phi,subst_index,ord,Order.mu,Search.mu,rem,subst_ap2,subst_pairT]

theorem chosen_at (f : PTm 2) (D a x s : PTm n) :
    Γ ⊢[PRAAx] inst2 (chosen f) s (parameters D a x) ≐ monus one (eqb (rep f D a x s) s) := by
  ipra_eval [chosen,address,parameters,subst_rep,subst_eqb]

theorem leader_spec (f : PTm 2) (x : PTm n) (hj : Γ ⊢[PRAAx] lt j (cycleCount f D a x)) :
    let t := leader f D a x j
    Γ ⊢[PRAAx] lt t (phi D) ⋏ rep f D a x t ≐ t ⋏ cycleIndex f D a x t ≐ j := by
  intro t
  have r := BoundedEnumeration.entry (f := chosen f) hj
  have fixed := Common.eq_of_eqb_compl_zero
    ((chosen_at f D a x t).eqSymm.eqTrans r.andE₂.andE₁)
  exact .andI r.andE₁ (.andI fixed ((congrAp2 _ fixed (.eqRefl _)).eqTrans r.andE₂.andE₂))

theorem cycle_index_spec (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let j := cycleIndex f D a x s
    Γ ⊢[PRAAx] leader f D a x j ≐ rep f D a x s ⋏ lt j (cycleCount f D a x) :=
  listed (rep_spec f x hD cop hs).andE₂.andE₂.andE₁
    ((chosen_at f D a x _).eqTrans (Common.eqb_compl_zero_of_eq (idempotent f x hD cop hs)))

theorem recover (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let j := cycleIndex f D a x s
    let i := offset f D a x s
    Γ ⊢[PRAAx] lt j (cycleCount f D a x) ⋏ lt i (ord a D) ⋏
      site D a (leader f D a x j) i ≐ s := by
  intro j i
  have hit := cycle_index_spec f x hD cop hs
  have pick := rep_spec f x hD cop hs
  let u := index f D a x s
  let v := monus (phi D) u
  have back := site_add (index f D a x s) (monus (phi D) (index f D a x s)) hD cop hs
  have endpt := site_of_order_dvd hD cop hs (Order.order_dvd_totient cop (Common.pos_of_one_le hD))
  refine .andI hit.andE₂ (.andI (div_mod_at (Common.succ_pos _)).andE₂ ?_)
  unfold j
  ipra_rw [hit.andE₁] using [subst_site]
  refine (site_rem v hD cop pick.andE₂.andE₂.andE₁).eqTrans ?_
  ipra_rw [pick.andE₂.andE₁] using [subst_site]
  ipra_rw [← eq_add_of_le pick.andE₁] at back using [subst_site]
  exact back.eqTrans endpt

theorem locate (f : PTm 2) (x : PTm n) {i : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hj : Γ ⊢[PRAAx] lt j (cycleCount f D a x)) (hi : Γ ⊢[PRAAx] lt i (ord a D)) :
    let t := site D a (leader f D a x j) i
    Γ ⊢[PRAAx] lt t (phi D) ⋏ cycleIndex f D a x t ≐ j ⋏ offset f D a x t ≐ i := by
  intro t
  have pick := leader_spec f x hj
  have ht := site_lt i hD cop pick.andE₁
  have label : Γ ⊢[PRAAx] cycleIndex f D a x t ≐ j :=
    (congrAp2 _ (rep_power f x i hD cop pick.andE₁) (.eqRefl _)).eqTrans pick.andE₂.andE₂
  have back := recover f x hD cop ht
  refine .andI ht (.andI label (site_injective hD cop pick.andE₁ back.andE₂.andE₁ hi ?_))
  have hit := back.andE₂.andE₂
  ipra_rw [label] at hit using [subst_site,subst_leader]
  exact hit

#print axioms locate
#print axioms chosen_at
#print axioms leader_spec
#print axioms cycle_index_spec
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit
