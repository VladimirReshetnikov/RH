import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.PowerReduction

/-! A canonical point of the orbit x, xa, xa², ... and
a computed distance to it. Membership is searched over a
single period, and minimality holds at every exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_intro ex_elim ex_least ex_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def walk (p d H a x i : PTm n) := mul p d H x (power p d H a i)
ipra_subst walk [subst_mul,subst_power]

def reaches : PTm 2 :=
  let z := fstT (var 1)
  let p := fstT z
  let d := fstT (sndT z)
  let H := fstT (sndT (sndT z))
  let a := sndT (sndT (sndT z))
  eqb (walk p d H a (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

def visited : PTm 2 :=
  exB reaches (fstT (var 1)) (pairT (fstT (sndT (var 1))) (pairT (sndT (sndT (var 1))) (var 0)))

def data (p d H a x : PTm n) := pairT (order p d H a) (pairT (args p d H a) x)
def least (p d H a x : PTm n) := wit visited (pw p d) (data p d H a x)
def distance (p d H a x : PTm n) :=
  wit reaches (order p d H a) (pairT (args p d H a) (pairT x (least p d H a x)))

ipra_subst data
ipra_subst least [wit]
ipra_subst distance [wit]

theorem reaches_at (p d H a x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 reaches i (pairT (args p d H a) (pairT x y)) ≐ eqb (walk p d H a x i) y := by
  unfold args
  ipra_eval [reaches,subst_walk]

theorem visited_at (p d H a x y : PTm n) :
    Γ ⊢[PRAAx] inst2 visited y (data p d H a x) ≐
      exB reaches (order p d H a) (pairT (args p d H a) (pairT x y)) := by
  unfold data
  ipra_eval [visited,exB,Foundations.BoundedReflection.allB]

variable {p d H a x i : PTm n}

theorem visits (p d H a x : PTm n) (hi : Γ ⊢[PRAAx] lt i (order p d H a)) :
    Γ ⊢[PRAAx] neg (inst2 visited (walk p d H a x i) (data p d H a x) ≐ zero) := by
  have b := (reaches_at (Γ := Γ) p d H a x (walk p d H a x i) i).eqTrans (eqb_of_eq (.eqRefl _))
  have ok := ex_intro reaches (.impI (succ_ne_zero' _ (b.wk.eqSymm.eqTrans .hyp0))) hi
  exact .impI (succ_ne_zero' _ (((visited_at _ _ _ _ _ _).eqTrans ok.wk).eqSymm.eqTrans .hyp0))

theorem least_le (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] member p d a) (x i : PTm n) :
    Γ ⊢[PRAAx] le (least p d H a x) (walk p d H a x i) := by
  have hi := (div_mod_at (Γ := Γ) (x := i) (Common.pos_of_one_le (order_pos p d H a))).andE₂
  have e := visits p d H a x hi
  unfold walk at e ⊢
  ipra_rw [(reduce h ha i).eqSymm] at e using [subst_mul,subst_inst2]
  ipra_cases (lt_or_le (mul p d H x (power p d H a i)) (least p d H a x)) as [small,ok] with [e]
  · exact .botE _ (e.impE (ex_least visited small))
  · exact ok

theorem arrive (h : Γ ⊢[PRAAx] valid p d H) (a x : PTm n) :
    Γ ⊢[PRAAx] walk p d H a x (distance p d H a x) ≐ least p d H a x := by
  have seen := visits (Γ := Γ) p d H a x (i := zero) (order_pos p d H a)
  have hit := ex_intro visited seen (bound h _ _)
  have ne := (ex_elim _ hit).andE₂
  ipra_cases (ex_cases reaches (order p d H a) (pairT (args p d H a) (pairT x (least p d H a x))))
    as [bad,ok] with [ne]
  · exact .botE _ (ne.impE ((visited_at _ _ _ _ _ _).eqTrans bad))
  have z := (ex_elim _ ok).andE₂
  ipra_cases (eq_or_ne (walk p d H a x (distance p d H a x)) (least p d H a x)) as [e,e] with [z]
  · exact e
  · exact .botE _ (z.impE ((reaches_at _ _ _ _ _ _ _).eqTrans (eqb_of_ne e)))

#print axioms least_le
#print axioms arrive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
