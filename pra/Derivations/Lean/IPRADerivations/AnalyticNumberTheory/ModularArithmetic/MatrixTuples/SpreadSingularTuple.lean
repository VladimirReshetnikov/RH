import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularLetter

/-! A radix word for s matrices with one marked position.
Every digit can be read without any hypothesis on the matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (p m x l t a : PTm n) := args p m (pairT x l) (pairT t a)

def atPosition (A : PTm 3) (v : PTm 2) : PTm 2 :=
  let z := var 1
  let w := fstT (sndT z)
  let u := sndT (sndT z)
  letter A v (fstT (fstT z)) (sndT (fstT z)) (fstT w) (sndT w) (fstT u) (sndT u) (var 0)

def tuple (A : PTm 3) (v : PTm 2) (p m s x l t a : PTm n) :=
  word (atPosition A v) (base p (succ m)) s (params p m x l t a)

def volume (p N s : PTm n) := pw (base p N) s

ipra_subst params
ipra_subst tuple
ipra_subst volume

theorem position_at (A : PTm 3) (v : PTm 2) (p m x l t a j : PTm n) :
    Γ ⊢[PRAAx] inst2 (atPosition A v) j (params p m x l t a) ≐ letter A v p m x l t a j := by
  unfold params args
  ipra_eval [atPosition,subst_letter]

theorem tuple_lt (A : PTm 3) (v : PTm 2) (p m s x l t a : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (tuple A v p m s x l t a) (volume p (succ m) s) :=
  below _ _ _ _ (base_large _ _ hp)

theorem read_tuple (A : PTm 3) (v : PTm 2) (p m s x l t a j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j s) :
    let B := base p (succ m)
    Γ ⊢[PRAAx] rem (quo (tuple A v p m s x l t a) (pw B j)) B ≐ letter A v p m x l t a j := by
  intro B
  have h := base_large p m hp
  refine (read_word _ _ _ _ _ h hj).eqTrans ?_
  exact (congrAp2 remF (position_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_two_le h) (letter_lt _ _ _ _ _ _ _ _ _ hp)).andE₂

theorem same_letter (A : PTm 3) (v : PTm 2) (p m s x y l t u a b j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j s)
    (e : Γ ⊢[PRAAx] tuple A v p m s x l t a ≐ tuple A v p m s y l u b) :
    Γ ⊢[PRAAx] letter A v p m x l t a j ≐ letter A v p m y l u b j :=
  (read_tuple _ _ _ _ _ _ _ _ _ _ hp hj).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)).eqTrans
      (read_tuple _ _ _ _ _ _ _ _ _ _ hp hj))

#print axioms tuple_lt
#print axioms same_letter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
