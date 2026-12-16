import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocations

/-! # Locate contributing pairs using just their two term indices

The second term determines the piece. A mixed pair needs distinct
pieces unless the second piece is zero. A diagonal pair needs a
common nonzero piece. Nonpositive pairings need no location. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open RationalMetricTraceInequalities (hsInner subst_hsInner)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PairData} {mixed : Bool} {tag X g : PTm 2}
variable {H s N M K P t J x z y v i j k m mask : PTm n}

def required (mixed : Bool) (a j : PTm n) :=
  if mixed then active true a j else active false a j ⋏ neg (j ≐ zero)

theorem subst_required {r : ℕ} (σ : Fin n → PTm r) (mixed : Bool) (a j : PTm n) :
    (required mixed a j).subst σ = required mixed (Syn.subst σ a) (Syn.subst σ j) := by
  cases mixed <;> simp [required,subst_active,Fm.subst,neg]

def routed (p : PairData) (mixed : Bool) (tag X : PTm 2) (H s J x z y i k m : PTm n) :=
  let a := pairT i z
  let j := inst2 tag m a
  let w := pairT i y
  required mixed (inst2 tag k a) j ⟶
    (rationalLE (hsInner H H (inst2 X k w) (inst2 X m w) s s) (natCode zero) ⋎
      p.located J x i j k m)

def routes (p : PairData) (mixed : Bool) (tag X : PTm 2) (H s N J x z y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      p.routed mixed tag X (Syn.shift (Syn.shift H)) (Syn.shift (Syn.shift s))
        (Syn.shift (Syn.shift J)) (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift z))
        (Syn.shift (Syn.shift y)) (Syn.shift (Syn.shift i)) (var 1) (var 0)))

def routing (p : PairData) (mixed : Bool) (tag X g : PTm 2) (H s N M J x z y v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ neg (inst2 g (var 0) (Syn.shift v) ≐ zero) ⟶
    p.routes mixed tag X (Syn.shift H) (Syn.shift s) (Syn.shift N) (Syn.shift J)
      (Syn.shift x) (Syn.shift z) (Syn.shift y) (var 0))

ipra_subst routed [subst_required,subst_located]
ipra_subst routes [Syn.shift_subst,Syn.subst_shift,subst_routed]
ipra_subst routing [Syn.shift_subst,Syn.subst_shift,subst_routes]

theorem routed_at (h : Γ ⊢[PRAAx] p.routes mixed tag X H s N J x z y i)
    (hk : Γ ⊢[PRAAx] lt k N) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] p.routed mixed tag X H s J x z y i k m := by
  ipra_specialize h at k as r with [hk] using [routes,subst_routed,Syn.subst_shift,Syn.shift_subst]
  have cancel (x : PTm n) : Syn.subst (Syn.inst m) (Syn.subst (fun i => var i.succ) x) = x :=
    Syn.subst_inst_shift m x
  ipra_elim r at m with [hm] using [subst_routed,cancel]

#print axioms routed_at

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
