import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselLift

/-! The nontrivial columns of the Bessel degree. The entry at index
i is k/2 minus its natural offset. In column k−1+h the new entry is
−w−2(h+1)H. Here H is the half gap. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselColumns

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extra (k m H : PTm n) := k+two*m*H

def lifted (k w H h : PTm n) := quo k two+w+two*succ h*H

def offset (k w H i : PTm n) :=
  let a := eqb (monus (pred k) i) zero
  monus one a * succ i + a * lifted k w H (monus i (pred k))

def gap (k w H h i : PTm n) := monus (lifted k w H h) (offset k w H i)

def data (k w H : PTm n) := pairT k (pairT w H)

def entry : PTm 2 :=
  let x := sndT (var 1)
  gap (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT (var 1)) (var 0)

def column (k w H h : PTm n) :=
  ap2 (prodF entry) (pred k+h) (pairT h (data k w H))

def columns : PTm 2 :=
  column (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def numerator (k m w H : PTm n) := ap2 (prodF columns) m (data k w H)

ipra_subst extra
ipra_subst lifted
ipra_subst offset
ipra_subst gap
ipra_subst data
ipra_subst column
ipra_subst numerator

theorem head (k w H i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pred k)) :
    Γ ⊢[PRAAx] offset k w H i ≐ succ i := by
  have ne : Γ ⊢[PRAAx] neg (monus (pred k) i ≐ zero) :=
    .impI (le_lt_absurd _ Prf.hyp0 hi.wk)
  dsimp only [offset]
  ipra_rw* [eqb_of_ne ne,monus_zero]
  ipra_ring

theorem tail (k w H h : PTm n) :
    Γ ⊢[PRAAx] offset k w H (pred k+h) ≐ lifted k w H h := by
  have e := eqb_of_eq (Γ := Γ) (monus_add (pred k) h)
  dsimp only [offset]
  ipra_rw* [e,monus_self,add_monus' h (pred k)] using [subst_lifted]
  ipra_ring

theorem entry_at (k w H h i : PTm n) :
    Γ ⊢[PRAAx] inst2 entry i (pairT h (data k w H)) ≐ gap k w H h i := by
  ipra_eval [entry,data,subst_gap]

theorem column_at (k w H h : PTm n) :
    Γ ⊢[PRAAx] inst2 columns h (data k w H) ≐ column k w H h := by
  ipra_eval [columns,data,subst_column]

theorem gap_le (k m w H h i : PTm n) (hh : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] le (gap k w H h i) (w+extra k m H) := by
  refine le_trans (Common.monus_le_self _ _) ?_
  unfold lifted extra
  have half := Division.quo_le_self (x := k) (Γ := Γ) (.eqRefl two)
  ipra_le sl half+2*sl hh*𝔞 H

theorem column_le (k m w H h : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hw : Γ ⊢[PRAAx] le one w) (hh : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] le (column k w H h) (pw (w+extra k m H) (k+m)) := by
  have pk := le_congr (.eqRefl _) (Common.pos_of_one_le hk).eqSymm (le_succ_self (pred k))
  refine le_trans ?_ (pw_le_pw_exp (le_trans hw (le_add_right _ _))
    (Common.add_le_add pk (le_of_lt hh)))
  refine prod_le_pow_of_bounded entry _ _ _ ?_
  ipra_enter [hi] with [hh] using [subst_data,subst_extra]
  exact le_congr (entry_at _ _ _ _ _).eqSymm (.eqRefl _) (gap_le _ _ _ _ _ _ hh)

theorem bound (k m w H : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hw : Γ ⊢[PRAAx] le one w) (small : Γ ⊢[PRAAx] le (two*m*extra k m H) w) :
    Γ ⊢[PRAAx] le (numerator k m w H) (pw w (m*(k+m))*pw two (k+m)) := by
  refine le_trans ?_ (SpreadBesselLift.degree w (extra k m H) k m hw small)
  refine prod_le_pow_of_bounded columns _ _ _ ?_
  ipra_enter [hh] with [hk,hw] using [subst_data,subst_extra]
  exact le_congr (column_at _ _ _ _).eqSymm (.eqRefl _) (column_le _ _ _ _ _ hk hw hh)

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselColumns
