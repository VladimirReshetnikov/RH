import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDigits

/-! Install digitwise addition and subtraction in the complete
series model. The box side and the dimension can depend on the
conductor and on the primitive frequency. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def add (q d : PTm 1) : PTm 2 :=
  let x := sndT (var 1)
  vector (inst1 q x) (inst1 d x) one (var 0) (fstT (var 1))

def subtract (q d : PTm 1) : PTm 2 :=
  let x := sndT (var 1)
  vector (inst1 q x) (inst1 d x) (pred (inst1 q x)) (var 0) (fstT (var 1))

theorem add_at (q d : PTm 1) (h i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (add q d) h (pairT i x) ≐ vector (inst1 q x) (inst1 d x) one h i := by
  ipra_eval [add,subst_vector,subst_inst1]

theorem subtract_at (q d : PTm 1) (h i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (subtract q d) h (pairT i x) ≐
      vector (inst1 q x) (inst1 d x) (pred (inst1 q x)) h i := by
  ipra_eval [subtract,subst_vector,subst_inst1]

theorem shifts (q d : PTm 1) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x)) :
    Γ ⊢[PRAAx] boundedLeftInverse (add q d) (subtract q d)
      (pw (inst1 q x) (inst1 d x)) (pairT i x) := by
  unfold boundedLeftInverse
  ipra_enter [hh] with [hq] using [subst_inst1]
  ipra_rw [add_at,subtract_at] using [subst_vector,subst_inst1]
  exact .andI (vector_lt _ _ _ _ _ hq) (undo _ _ _ _ hq hh)

theorem all_shifts (q d : PTm 1) (x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 q x)) :
    Γ ⊢[PRAAx] translations (add q d) (subtract q d) (pw (inst1 q x) (inst1 d x)) x := by
  unfold translations
  ipra_enter [_hi] with [hq] using [subst_inst1,subst_boundedLeftInverse]
  exact shifts q d _ _ hq

def shiftedModel (Z : Panel) (E : PTm 2) (K f L d q : PTm 1) :=
  complete Z (add q d) (subtract q d) E K f L d q

theorem shifted_test (Z : Panel) (E U R F G : PTm 2)
    (K f L d q : PTm 1) (x r : PTm n) :
    let m := inst1 q x
    let k := inst1 K x
    let j := inst1 f x
    let b := inst1 L x
    let t := inst1 d x
    let N := pw m t
    let W := pointScale k j b t m
    (Γ ⊢[PRAAx] le two m) →
    (Γ ⊢[PRAAx] le m (succ k)) →
    (Γ ⊢[PRAAx] le (r+(two*j+num 7)) t) →
    (Γ ⊢[PRAAx] covers E U R N (pw m r) x) →
    (Γ ⊢[PRAAx] affine (add q d) E F G Z N x W (b*W) (N*b*W)) →
    (Γ ⊢[PRAAx] (shiftedModel Z E K f L d q).tests (pw m (j+num 3)) (common k j b t) x) := by
  intro m k j b t N W hq cut gap cover fit
  exact complete_test Z (add q d) (subtract q d) E U R F G K f L d q x r
    hq cut gap (all_shifts q d x hq) cover fit

#print axioms shifted_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
