import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularChecks

/-! Test a vector word for a normalized kernel vector. The first
nonzero digit must be inside the dimension and have value one.
All rows must have zero image. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accepts (p N w l u : PTm n) :=
  let q := pivot p N u
  eqb (monus (succ q) N) zero * eqb (digit p u q) one * eqb (vanishes p N w l u) one

def candidate : PTm 2 :=
  let z := var 1
  accepts (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z)) (var 0)

ipra_subst accepts

theorem candidate_at (p N w l u : PTm n) :
    Γ ⊢[PRAAx] inst2 candidate u (args p N w l) ≐ accepts p N w l u := by
  unfold args
  ipra_eval [candidate,subst_accepts]

private theorem parts {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a*b ≐ zero)) :
    Γ ⊢[PRAAx] neg (a ≐ zero) ⋏ neg (b ≐ zero) :=
  .andI (.impI (h.wk.impE (mul_eq_zero_of_left .hyp0)))
    (.impI (h.wk.impE (mul_eq_zero_of_right .hyp0)))

theorem candidate_read (p N w l u : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 candidate u (args p N w l) ≐ zero)) :
    let q := pivot p N u
    Γ ⊢[PRAAx] lt q N ⋏ digit p u q ≐ one ⋏ vanishes p N w l u ≐ one := by
  intro q
  have a : Γ ⊢[PRAAx] neg (accepts p N w l u ≐ zero) :=
    .impI (h.wk.impE ((candidate_at _ _ _ _ _).eqTrans .hyp0))
  have b := parts a
  have c := parts b.andE₁
  exact .andI (eq_of_eqb_ne c.andE₁) (.andI (eq_of_eqb_ne c.andE₂) (eq_of_eqb_ne b.andE₂))

theorem candidate_of (p N w l u : PTm n)
    (hq : Γ ⊢[PRAAx] lt (pivot p N u) N)
    (hd : Γ ⊢[PRAAx] digit p u (pivot p N u) ≐ one)
    (hv : Γ ⊢[PRAAx] vanishes p N w l u ≐ one) :
    Γ ⊢[PRAAx] neg (inst2 candidate u (args p N w l) ≐ zero) := by
  refine nz_of_one ((candidate_at _ _ _ _ _).eqTrans ?_)
  exact (congrMul (congrMul (eqb_of_eq hq) (eqb_of_eq hd)) (eqb_of_eq hv)).eqTrans
    ((congrMul (one_mul _) (.eqRefl _)).eqTrans (one_mul _))

/-! Search the places of a tuple, testing every vector
word at each place. The word used in the count is the
same word on which the decision is made. -/

def query (p N w : PTm n) := pairT (pairT p N) w

def atPlace (p N w l : PTm n) := exB candidate (pw p N) (args p N w l)

def placeTest : PTm 2 :=
  let z := var 1
  atPlace (fstT (fstT z)) (sndT (fstT z)) (sndT z) (var 0)

def failure (p N s w : PTm n) := exB placeTest s (query p N w)

def rejects : PTm 2 :=
  let z := var 1
  failure (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (var 0)

def badPlace (p N s w : PTm n) := wit placeTest s (query p N w)

def badVector (p N w l : PTm n) := wit candidate (pw p N) (args p N w l)

ipra_subst query
ipra_subst atPlace [exB,allB,subst_ap2]
ipra_subst failure [exB,allB,subst_ap2]
ipra_subst badPlace [wit]
ipra_subst badVector [wit]

theorem place_test_at (p N w l : PTm n) :
    Γ ⊢[PRAAx] inst2 placeTest l (query p N w) ≐ atPlace p N w l := by
  unfold query
  ipra_eval [placeTest,subst_atPlace]

theorem rejects_at (p N s t w : PTm n) :
    Γ ⊢[PRAAx] inst2 rejects w (args p N s t) ≐ failure p N s w := by
  unfold args
  ipra_eval [rejects,subst_failure]

theorem locate (p N s t w : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 rejects w (args p N s t) ≐ zero)) :
    let l := badPlace p N s w
    let u := badVector p N w l
    Γ ⊢[PRAAx] lt l s ⋏ lt u (pw p N) ⋏ neg (inst2 candidate u (args p N w l) ≐ zero) := by
  intro l u
  have failed : Γ ⊢[PRAAx] neg (failure p N s w ≐ zero) :=
    .impI (h.wk.impE ((rejects_at _ _ _ _ _).eqTrans .hyp0))
  have a := found placeTest failed
  have b : Γ ⊢[PRAAx] neg (atPlace p N w l ≐ zero) :=
    .impI (a.andE₂.wk.impE ((place_test_at _ _ _ _).eqTrans .hyp0))
  exact .andI a.andE₁ (found candidate b)

theorem reject (p N s t w l u : PTm n)
    (hl : Γ ⊢[PRAAx] lt l s) (hu : Γ ⊢[PRAAx] lt u (pw p N))
    (hq : Γ ⊢[PRAAx] lt (pivot p N u) N) (hd : Γ ⊢[PRAAx] digit p u (pivot p N u) ≐ one)
    (hv : Γ ⊢[PRAAx] vanishes p N w l u ≐ one) :
    Γ ⊢[PRAAx] inst2 rejects w (args p N s t) ≐ one := by
  have a := ex_intro candidate (candidate_of _ _ _ _ _ hq hd hv) hu
  have b := nz_of_one ((place_test_at _ _ _ _).eqTrans a)
  exact (rejects_at _ _ _ _ _).eqTrans (ex_intro placeTest b hl)

#print axioms candidate_read
#print axioms candidate_of
#print axioms locate
#print axioms reject

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
