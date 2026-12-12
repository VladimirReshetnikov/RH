import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadKrylovList

/-! A level cut in a matrix with a distinguished chain.
The only entry crossing from levels ≤ t to levels > t is
in row t+1 and column t. The level function need not be
injective, so a block can contain extra coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossing (X : PTm 3) (h d : PTm 2) (p N z i t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 h (var 0) (Syn.shift z)) (Syn.shift t) ⟶
    rem (inst3 X (Syn.shift i) (var 0) (Syn.shift z)) (Syn.shift p) ≐
    rem (eqb (Syn.shift t) (var 0) *
      (eqb (succ (Syn.shift t)) (Syn.shift i) * inst2 d (Syn.shift t) (Syn.shift z))) (Syn.shift p))

def leading (v h d : PTm 2) (p N z t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift t) (inst2 h (var 0) (Syn.shift z)) ⟶
    rem (inst2 v (var 0) (pairT (Syn.shift t) (Syn.shift z))) (Syn.shift p) ≐
    rem (eqb (Syn.shift t) (var 0) * ap2 (prodF d) (Syn.shift t) (Syn.shift z)) (Syn.shift p))

ipra_subst crossing [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2,subst_inst3]
ipra_subst leading [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem at_cut (X : PTm 3) (h d : PTm 2) (p N z i t s : PTm n)
    (a : Γ ⊢[PRAAx] crossing X h d p N z i t) (hs : Γ ⊢[PRAAx] lt s N)
    (low : Γ ⊢[PRAAx] le (inst2 h s z) t) :
    Γ ⊢[PRAAx] rem (inst3 X i s z) p ≐ rem (eqb t s * (eqb (succ t) i * inst2 d t z)) p := by
  ipra_elim a at s with [hs,low] using [crossing,subst_inst3]

theorem at_front (v h d : PTm 2) (p N z t s : PTm n)
    (a : Γ ⊢[PRAAx] leading v h d p N z t) (hs : Γ ⊢[PRAAx] lt s N)
    (high : Γ ⊢[PRAAx] le t (inst2 h s z)) :
    Γ ⊢[PRAAx] rem (inst2 v s (pairT t z)) p ≐ rem (eqb t s * ap2 (prodF d) t z) p := by
  ipra_elim a at s with [hs,high] using [leading]

theorem through_cut (X : PTm 3) (v h d : PTm 2) (p N z i t s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] crossing X h d p N z i t)
    (b : Γ ⊢[PRAAx] leading v h d p N z t)
    (ht : Γ ⊢[PRAAx] inst2 h t z ≐ t) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] rem (inst3 X i s z * inst2 v s (pairT t z)) p ≐
      rem (eqb t s * (eqb (succ t) i * ap2 (prodF d) (succ t) z)) p := by
  ipra_cases (eq_or_ne t s) as [hit,off] with [hp,a,b,ht,hs]
  · have same := (congrInst2 h hit.eqSymm (.eqRefl z)).eqTrans ht
    have e := rem_mul_congr (Common.pos_of_two_le hp)
      (at_cut _ _ _ _ _ _ _ _ _ a hs (le_congr same.eqSymm (.eqRefl _) (le_refl t)))
      (at_front _ _ _ _ _ _ _ _ b hs (le_congr (.eqRefl _) same.eqSymm (le_refl t)))
    refine e.eqTrans (congrAp2 remF ?_ (.eqRefl _))
    ipra_rw* [eqb_of_eq hit,LeanProofs.IPRA.prod_succ d t z]
    unfold inst2
    ipra_ring
  · ipra_rw [eqb_of_ne off,zero_mul]
    ipra_cases (lt_or_le (inst2 h s z) t) as [low,high] with [hp,a,b,off,hs]
    · have e := at_cut _ _ _ _ _ _ _ _ _ a hs (le_of_lt low)
      ipra_rw [eqb_of_ne off,zero_mul] at e
      exact (rem_mul_congr (Common.pos_of_two_le hp) e (.eqRefl _)).eqTrans
        (congrAp2 remF (zero_mul _) (.eqRefl _))
    · have e := at_front _ _ _ _ _ _ _ _ b hs high
      ipra_rw [eqb_of_ne off,zero_mul] at e
      exact (rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) e).eqTrans
        (congrAp2 remF (mul_zero _) (.eqRefl _))

theorem indicator (t s x : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB (var 1)) s (pairT t x) ≐ eqb t s*x := by
  rw [inst2_dB]
  ipra_rw [fst_pair, snd_pair] using [subst_inst2]

theorem at_level (X : PTm 3) (v h d : PTm 2) (p N z i t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] crossing X h d p N z i t)
    (b : Γ ⊢[PRAAx] leading v h d p N z t)
    (ht : Γ ⊢[PRAAx] inst2 h t z ≐ t) (ltN : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] rem (dot (rowB X) v N (pairT i z) (pairT t z)) p ≐
      rem (eqb (succ t) i * ap2 (prodF d) (succ t) z) p := by
  let x := eqb (succ t) i * ap2 (prodF d) (succ t) z
  have s : Γ ⊢[PRAAx] ap2 (sumF (dB (var 1))) N (pairT t x) ≐ x :=
    sum_delta (var 1) (x := x) ltN
  refine Prf.eqTrans ?_ (congrAp2 remF s (.eqRefl p))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hs] with [hp,a,b,ht] using [subst_crossing,subst_leading,x]
  ipra_rw [mixed_at, row_at, indicator] using [subst_inst2, subst_inst3]
  exact through_cut X v h d _ _ _ _ _ _ hp a b ht hs

#print axioms at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
