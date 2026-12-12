import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAtlas

/-! Pick the first oriented chart with a fixed label. The
relative isometry to this reference chart supplies the second
search key. Both searches are bounded primitive recursions. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAnchor

open_ipra
open SpreadNeighborAtlas

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (f : PTm 2) : PTm 2 :=
  monus one (eqb (inst2 f (var 0) (sndT (var 1))) (fstT (var 1)))

def search (f : PTm 2) (N x key : PTm n) := Search.mu (test f) N (pairT key x)

def key (A : Atlas) (d x : PTm n) := pairT (cost A d x) (label A d x)

def keys (A : Atlas) : PTm 2 := key A (var 0) (var 1)

def anchor (A : Atlas) (j x : PTm n) := search (keys A) (bound A x) x (pairT zero j)

def motion (A : Atlas) (d x : PTm n) :=
  inst2 A.relative d (pairT (anchor A (label A d x) x) x)

def ticket (A : Atlas) (d x : PTm n) := pairT (key A d x) (motion A d x)

def tickets (A : Atlas) : PTm 2 := ticket A (var 0) (var 1)

def recover (A : Atlas) (g j x : PTm n) :=
  search (tickets A) (bound A x) x (pairT (pairT zero j) g)

ipra_subst search [Search.mu]
ipra_subst key [subst_cost,subst_label]
ipra_subst anchor [subst_search,subst_bound]
ipra_subst motion [subst_anchor,subst_label]
ipra_subst ticket [subst_key,subst_motion]
ipra_subst recover [subst_search,subst_bound]

theorem test_at (f : PTm 2) (d x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (test f) d (pairT j x) ≐ monus one (eqb (inst2 f d x) j) := by
  ipra_eval [test]
  exact congrMonus (.eqRefl _) (Common.congrEqb (congrInst2 f (.eqRefl _) (snd_pair _ _)) (.eqRefl _))

theorem found (f : PTm 2) (N x j d : PTm n) (hd : Γ ⊢[PRAAx] lt d N)
    (e : Γ ⊢[PRAAx] inst2 f d x ≐ j) :
    Γ ⊢[PRAAx] inst2 f (search f N x j) x ≐ j := by
  have zeroTest := ((test_at (Γ := Γ) f d x j).eqTrans (congrMonus (.eqRefl one) (eqb_of_eq e))).eqTrans
    (monus_self _)
  have s := Search.search_found (f := test f) zeroTest hd
  exact Common.eq_of_eqb_compl_zero ((test_at f _ _ _).eqSymm.eqTrans s.andE₂.andE₁)

theorem keys_at (A : Atlas) (d x : PTm n) : inst2 (keys A) d x = key A d x := by
  simp only [keys,inst2,subst_key,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem tickets_at (A : Atlas) (d x : PTm n) : inst2 (tickets A) d x = ticket A d x := by
  simp only [tickets,inst2,subst_ticket,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem first (A : Atlas) (d x : PTm n) (h : Γ ⊢[PRAAx] live A d x)
    (hd : Γ ⊢[PRAAx] lt d (bound A x)) :
    let a := anchor A (label A d x) x
    Γ ⊢[PRAAx] live A a x ⋏ label A a x ≐ label A d x := by
  have e : Γ ⊢[PRAAx] inst2 (keys A) d x ≐ pairT zero (label A d x) := by
    rw [keys_at]
    exact congrPairT (zero_cost A d x h) (.eqRefl _)
  have read := found _ _ _ _ _ hd e
  rw [keys_at] at read
  unfold key at read
  exact .andI (of_zero_cost _ _ _ ((fst_pair _ _).eqSymm.eqTrans
    ((congrFst read).eqTrans (fst_pair _ _)))) ((snd_pair _ _).eqSymm.eqTrans
      ((congrSnd read).eqTrans (snd_pair _ _)))

theorem second (A : Atlas) (d x : PTm n) (h : Γ ⊢[PRAAx] live A d x)
    (hd : Γ ⊢[PRAAx] lt d (bound A x)) :
    let a := recover A (motion A d x) (label A d x) x
    Γ ⊢[PRAAx] live A a x ⋏ (label A a x ≐ label A d x) ⋏ (motion A a x ≐ motion A d x) := by
  have e : Γ ⊢[PRAAx] inst2 (tickets A) d x ≐ pairT (pairT zero (label A d x)) (motion A d x) := by
    rw [tickets_at]
    exact congrPairT (congrPairT (zero_cost A d x h) (.eqRefl _)) (.eqRefl _)
  have read := found _ _ _ _ _ hd e
  rw [tickets_at] at read
  unfold ticket key at read
  have part := (fst_pair _ _).eqSymm.eqTrans ((congrFst read).eqTrans (fst_pair _ _))
  have c := (fst_pair _ _).eqSymm.eqTrans ((congrFst part).eqTrans (fst_pair _ _))
  have j := (snd_pair _ _).eqSymm.eqTrans ((congrSnd part).eqTrans (snd_pair _ _))
  have m := (snd_pair _ _).eqSymm.eqTrans ((congrSnd read).eqTrans (snd_pair _ _))
  exact .andI (of_zero_cost _ _ _ c) (.andI j m)

#print axioms first
#print axioms second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAnchor
