import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassFibers

/-! For each marked vector p with complement j the a automorphisms
of j give distinct transports in the b automorphisms of the
ambient class. The inverse reads both p and the automorphism index.
It is unconstrained off these transports. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassTransports

open_ipra
open SpreadMassFibers (count graph total at_most column_at count_at)
open SpreadResidueInjection (count_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mark (back : PTm 2) : PTm 2 := fstT (inst2 back (var 0) (var 1))

def index (back : PTm 2) : PTm 2 := sndT (inst2 back (var 0) (sndT (var 1)))

def injection (forward back : PTm 2) (a b p z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift a) ⟶
    let g := inst2 forward (var 0) (pairT (Syn.shift p) (Syn.shift z))
    lt g (Syn.shift b) ⋏ (inst2 back g (Syn.shift z) ≐ pairT (Syn.shift p) (var 0)))

def transports (tag forward back : PTm 2) (a b n₀ j owner t x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift n₀) ⟶
    (inst2 tag (var 0) (Syn.shift x) ≐ Syn.shift j) ⟶
      (Syn.shift owner ≐ Syn.shift t) ⋏
      injection forward back (Syn.shift a) (Syn.shift b) (var 0) (Syn.shift z))

ipra_subst injection [Syn.subst_shift,Syn.shift_subst]
ipra_subst transports [Syn.subst_shift,Syn.shift_subst]

theorem mark_at (back : PTm 2) (g z : PTm n) :
    Γ ⊢[PRAAx] inst2 (mark back) g z ≐ fstT (inst2 back g z) := by
  ipra_eval [mark]

theorem index_at (back : PTm 2) (g p z : PTm n) :
    Γ ⊢[PRAAx] inst2 (index back) g (pairT p z) ≐ sndT (inst2 back g z) := by
  ipra_eval [index]
  exact congrSnd (congrInst2 back (.eqRefl g) (snd_pair p z))

theorem image (forward back : PTm 2) (a b p z : PTm n)
    (h : Γ ⊢[PRAAx] injection forward back a b p z) :
    Γ ⊢[PRAAx] le a (count (mark back) b p z) := by
  refine le_congr (Common.mul_one_right _) (.eqRefl _) (count_lower forward (index back)
    (colB (graph (mark back))) a b (pairT p z) (pairT p z) one ?_)
  ipra_enter [hi]
  have e := h.allOpen.wk.impE hi
  refine .andI e.andE₁ (.andI ?_ ?_)
  · exact (index_at _ _ _ _).eqTrans ((congrSnd e.andE₂).eqTrans (snd_pair _ _))
  · have same := (mark_at _ _ _).eqTrans ((congrFst e.andE₂).eqTrans (fst_pair _ _))
    exact le_congr (.eqRefl _) ((column_at _ _ _ _).eqTrans (eqb_of_eq same)).eqSymm (le_refl _)

theorem cell (tag forward back : PTm 2) (a b n₀ j owner t x z p : PTm n)
    (h : Γ ⊢[PRAAx] transports tag forward back a b n₀ j owner t x z)
    (hp : Γ ⊢[PRAAx] lt p n₀) :
    Γ ⊢[PRAAx] le (eqb (inst2 tag p x) j*a) (eqb owner t*count (mark back) b p z) := by
  ipra_rcases eq_or_ne (inst2 tag p x) j as e | e with [hp,h]
  · have row : (inst2 tag p x ≐ j) :: Γ ⊢[PRAAx] (owner ≐ t) ⋏ injection forward back a b p z := by
      ipra_elim h at p with [hp,e] using [transports,subst_injection]
    ipra_rw [eqb_of_eq e,eqb_of_eq row.andE₁,one_mul,one_mul]
    exact image _ _ _ _ _ _ row.andE₂
  · ipra_rw [eqb_of_ne e,zero_mul]
    exact zero_le _

theorem fiber (tag forward back : PTm 2) (a b n₀ j owner t x z : PTm n)
    (h : Γ ⊢[PRAAx] transports tag forward back a b n₀ j owner t x z) :
    Γ ⊢[PRAAx] le (count tag n₀ j x*a) (eqb owner t*b) := by
  refine le_trans ?_ (mul_le_mul_left _ (at_most (mark back) b n₀ z))
  unfold count total
  ipra_sum_lin on n₀ [hp] with [h] using [subst_transports]
  ipra_rw [column_at,count_at]
  exact cell _ _ _ _ _ _ _ _ _ _ _ _ h hp

#print axioms fiber

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassTransports
