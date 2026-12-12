import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.Search
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics

/-! A nonzero vector of residues has a nonzero frequency under
an invertible pairing. B stores columns and C stores rows, with
C·Bᵀ = I mod P. The proof computes a coordinate rather than using
a contrapositive of universal vanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFrequencyPairing

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (M B : PTm 2) : PTm 2 :=
  inst2 M (var 0) (fstT (var 1)) * inst2 B (var 0) (sndT (var 1))
def dot (M B : PTm 2) (D x y : PTm n) := ap2 (sumF (body M B)) D (pairT x y)
def row (B : PTm 2) : PTm 2 :=
  inst2 B (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
def constraint (B C : PTm 2) (D P z j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶ rem (dot C (row B) (Syn.shift D)
    (pairT (Syn.shift j) (Syn.shift z)) (pairT (var 0) (Syn.shift z))) (Syn.shift P) ≐
      rem (eqb (Syn.shift j) (var 0)) (Syn.shift P))
def inverse (B C : PTm 2) (D P z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    constraint B C (Syn.shift D) (Syn.shift P) (Syn.shift z) (var 0))

def kernel (M B C : PTm 2) : PTm 3 :=
  let j := fstT (var 2)
  let x := fstT (sndT (var 2))
  let z := sndT (sndT (var 2))
  inst2 C (var 0) (pairT j z) * (inst2 M (var 1) x * inst2 B (var 1) (pairT (var 0) z))

def test (M B : PTm 2) : PTm 2 :=
  let D := fstT (var 1)
  let P := fstT (sndT (var 1))
  let x := fstT (sndT (sndT (var 1)))
  let z := sndT (sndT (sndT (var 1)))
  eqb (rem (dot M B D x (pairT (var 0) z)) P) zero
def data (D P x z : PTm n) := pairT D (pairT P (pairT x z))
def index (M B : PTm 2) (D P x z : PTm n) :=
  Search.mu (test M B) D (data D P x z)

ipra_subst dot
ipra_subst data
ipra_subst constraint [Syn.subst_shift,Syn.shift_subst,subst_dot]
ipra_subst inverse [Syn.subst_shift,Syn.shift_subst,subst_constraint]
ipra_subst index [Search.mu,subst_data]

theorem body_at (M B : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (body M B) i (pairT x y) ≐ inst2 M i x * inst2 B i y := by
  ipra_eval [body]
  exact congrMul (congrInst2 _ (.eqRefl _) (fst_pair _ _)) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem row_at (B : PTm 2) (i k z : PTm n) :
    Γ ⊢[PRAAx] inst2 (row B) k (pairT i z) ≐ inst2 B i (pairT k z) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT i z] (row B) ≐ _
  simp only [row,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair]

theorem kernel_at (M B C : PTm 2) (i k j x z : PTm n) :
    Γ ⊢[PRAAx] inst3 (kernel M B C) k i (pairT j (pairT x z)) ≐
      inst2 C k (pairT j z) * (inst2 M i x * inst2 B i (pairT k z)) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,i,pairT j (pairT x z)] (kernel M B C) ≐ _
  simp only [kernel,subst_inst2,subst_pairT,subst_fstT,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_rw* [fst_pair,snd_pair]

theorem test_at (M B : PTm 2) (k D P x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (test M B) k (data D P x z) ≐
      eqb (rem (dot M B D x (pairT k z)) P) zero := by
  ipra_eval [test,data,subst_dot]

theorem column (M B C : PTm 2) (i j D x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (kernel M B C)) i (pairT D (pairT j (pairT x z))) ≐
      inst2 M i x * dot C (row B) D (pairT j z) (pairT i z) := by
  refine (pB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [hk]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,kernel_at,body_at,row_at]
  ipra_ring

theorem coordinate (M B C : PTm 2) (k j D x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (kernel M B C)) k (pairT D (pairT j (pairT x z))) ≐
      inst2 C k (pairT j z) * dot M B D x (pairT k z) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [hi]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair,kernel_at,body_at]

def vanishing (M B : PTm 2) (D P x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    rem (dot M B (Syn.shift D) (Syn.shift x) (pairT (var 0) (Syn.shift z))) (Syn.shift P) ≐ zero)

theorem zero_at (M B C : PTm 2) (D P x z j : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] inverse B C D P z)
    (hj : Γ ⊢[PRAAx] lt j D) (g : Γ ⊢[PRAAx] vanishing M B D P x z) :
    Γ ⊢[PRAAx] rem (inst2 M j x) P ≐ zero := by
  have r : Γ ⊢[PRAAx] constraint B C D P z j := by
    ipra_elim h at j with [hj] using [subst_constraint]
  have e : Γ ⊢[PRAAx] ap2 (sumF zero) D zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [hi]
    simp only [inst2,PTm.subst_zero]
    exact .eqRefl _
  have pos := Common.pos_of_one_le hP
  let a := pairT D (pairT j (pairT x z))
  refine (congrAp2 remF (sum_delta M hj).eqSymm (.eqRefl _)).eqTrans ?_
  refine (rem_sum_congr _ (pB (kernel M B C)) _ a D pos ?_).eqTrans ?_
  · ipra_enter [hi] with [hP] using [a]
    rw [inst2_dB]
    ipra_rw [fst_pair,snd_pair,column,mul_comm]
    exact rem_mul_congr (Common.pos_of_one_le hP) (.eqRefl _) (r.allOpen.wk.impE hi).eqSymm
  · refine (congrAp2 remF (fubini _ _ _ _).eqSymm (.eqRefl _)).eqTrans ?_
    refine (rem_sum_congr _ zero _ zero D pos ?_).eqTrans
      ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_zero _))
    ipra_enter [hk] with [hP] using [a]
    ipra_rw [coordinate]
    refine (rem_mul_congr (Common.pos_of_one_le hP) (.eqRefl _)
      ((g.allOpen.wk.impE hk).eqTrans (rem_zero _).eqSymm)).eqTrans ?_
    simp only [inst2,PTm.subst_zero]
    ipra_rw [mul_zero]

theorem select (M B C : PTm 2) (D P x z j : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] inverse B C D P z)
    (hj : Γ ⊢[PRAAx] lt j D) (hz : Γ ⊢[PRAAx] le one (rem (inst2 M j x) P)) :
    let k := index M B D P x z
    Γ ⊢[PRAAx] lt k D ⋏ le one (rem (dot M B D x (pairT k z)) P) := by
  intro k
  have small : Γ ⊢[PRAAx] lt k D := by
    ipra_rcases lt_or_le k D as a | b with [hP,h,hj,hz] using [k,subst_index,subst_inverse]
    · exact a
    · refine .botE _ ((OrderTactics.ne_zero_of_one_le hz).impE ?_)
      refine zero_at M B C _ _ _ _ _ hP h hj ?_
      ipra_enter [hi] with [b] using [k,subst_index,subst_dot]
      have no := Search.search_minimal (lt_of_lt_of_le hi b)
      refine .orE (eq_or_ne _ _) .hyp0 ?_
      exact .botE _ (no.wk.impE ((test_at _ _ _ _ _ _ _).eqTrans (eqb_of_ne .hyp0)))
  have a := ((Search.search_spec (Γ := Γ) (f := test M B) D j (data D P x z)).andE₂.andE₁.impE small)
  have b := (test_at M B k D P x z).eqSymm.eqTrans a
  refine .andI small (OrderTactics.one_le_of_ne_zero (.impI ?_))
  exact (OrderTactics.ne_zero_of_one_le (le_refl one)).impE ((eqb_of_eq .hyp0).eqSymm.eqTrans b.wk)

#print axioms select

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFrequencyPairing
