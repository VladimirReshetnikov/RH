import IPRADerivations.Combinatorics.WeightedTests.MatrixDualAction

/-! # Invert a regular action by taking the relative index of the origin

For a table acting on itself, the transport law supplies a right inverse
for each matrix. Apply this twice to get a left inverse too. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Analysis.FiniteInjectionInverse (injective)
open private distinctRow from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse
open ResiduePivot (matVec_lt packed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A p : PTm 2} {G q d f z u g j v : PTm n}

def neutralAt (A : PTm 2) (q d z j : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶
    valAt A (Syn.shift q) (Syn.shift d) zero (Syn.shift j) (Syn.shift z) (var 0) ≐ var 0)

def neutral (A : PTm 2) (q d f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ neutralAt A (Syn.shift q) (Syn.shift d) (Syn.shift z) (var 0))

ipra_subst neutralAt [Syn.shift_subst,Syn.subst_shift,subst_valAt,pw]
ipra_subst neutral [Syn.shift_subst,Syn.subst_shift,subst_neutralAt]

theorem neutral_at (id : Γ ⊢[PRAAx] neutral A q d f z) (hj : Γ ⊢[PRAAx] lt j f)
    (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] valAt A q d zero j z v ≐ v := by
  have row : Γ ⊢[PRAAx] neutralAt A q d z j := by
    ipra_elim id at j with [hj] using [neutral,subst_neutralAt]
  ipra_elim row at v with [hv] using [neutralAt,subst_valAt,pw]

theorem regular_right (id : Γ ⊢[PRAAx] neutral A q d f z)
    (tr : Γ ⊢[PRAAx] transports p A A G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] valAt A q d g j z (valAt A q d (inst2 p zero (pairT g u)) j z v) ≐ v :=
  (transports_at tr hg (h := zero) (le_trans (Common.one_le_succ _) hg) hj hv).andE₁.eqTrans
    (neutral_at id hj hv)

theorem regular_left (hq : Γ ⊢[PRAAx] le one q)
    (range : Γ ⊢[PRAAx] relativeRange p G u) (id : Γ ⊢[PRAAx] neutral A q d f z)
    (tr : Γ ⊢[PRAAx] transports p A A G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] valAt A q d (inst2 p zero (pairT g u)) j z (valAt A q d g j z v) ≐ v := by
  let s := inst2 p zero (pairT g u)
  let t := inst2 p zero (pairT s u)
  have hs : Γ ⊢[PRAAx] lt s G := relative_in_range range hg (le_trans (Common.one_le_succ _) hg)
  have rt := regular_right id tr hs hj hv
  have ht : Γ ⊢[PRAAx] lt (valAt A q d t j z v) (pw q d) := matVec_lt _ _ _ _ hq
  have eq := (valAt_congr A q d g j z rt.eqSymm).eqTrans (regular_right id tr hg hj ht)
  exact (valAt_congr A q d s j z eq).eqTrans rt

theorem regular_units (hq : Γ ⊢[PRAAx] le one q)
    (range : Γ ⊢[PRAAx] relativeRange p G u) (id : Γ ⊢[PRAAx] neutral A q d f z)
    (tr : Γ ⊢[PRAAx] transports p A A G q d f u z) :
    Γ ⊢[PRAAx] units A G q d f z := by
  unfold units unitAt injective distinctRow
  ipra_enter [hg,hj,hx,hy,eq] with [hq,range,id,tr] using
    [subst_relativeRange,subst_neutral,subst_transports,subst_inst2,subst_space,subst_atRow,pw]
  have e := (packed_at A _ _ _ _).eqSymm.eqTrans (eq.eqTrans (packed_at A _ _ _ _))
  exact (regular_left hq range id tr hg hj hx).eqSymm.eqTrans
    ((valAt_congr A _ _ _ _ _ e).eqTrans (regular_left hq range id tr hg hj hy))

theorem regular_transports (hq : Γ ⊢[PRAAx] le two q)
    (range : Γ ⊢[PRAAx] relativeRange p G u) (id : Γ ⊢[PRAAx] neutral A q d f (space q d z))
    (tr : Γ ⊢[PRAAx] transports p A A G q d f u (space q d z)) :
    let w := space q d z
    Γ ⊢[PRAAx] transports p (dualRows A) (dualRows A) G q d f u w ⋏
      adjointOn A (dualRows A) G q d f w := by
  have allUnits := regular_units (le_trans Common.one_le_two hq) range id tr
  exact computed_transports hq range allUnits allUnits tr

#print axioms regular_left
#print axioms regular_units
#print axioms regular_transports

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
