import IPRADerivations.Core.Descent
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.BinderTactics

/-! Clear all reciprocal group orders with one finite product. Each
rank can have a different class count. The rank-specific input is
the pair (rank, common data), so the neighboring ranks really use
the same integer for every weight. Empty rows contribute one. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDenominator

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (R : PTm 1) (O : PTm 2) (y : PTm n) :=
  ap2 (prodF O) (inst1 R y) y
def body (R : PTm 1) (O : PTm 2) : PTm 2 := row R O (pairT (var 0) (var 1))
def common (R : PTm 1) (O : PTm 2) (H x : PTm n) := ap2 (prodF (body R O)) H x
def denominator (R : PTm 1) (O : PTm 2) (H : PTm 1) : PTm 1 :=
  common R O (inst1 H (sndT (var 0))) (sndT (var 0))
def amount (O : PTm 2) (D : PTm 1) : PTm 2 :=
  quo (inst1 D (var 1)) (inst2 O (var 0) (var 1))
def positive (O : PTm 2) (J x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ le one (inst2 O (var 0) (Syn.shift x)))
def valid (R : PTm 1) (O : PTm 2) (H x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    positive O (inst1 R (pairT (var 0) (Syn.shift x))) (pairT (var 0) (Syn.shift x)))
def priced (O W : PTm 2) (J K x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ le one (inst2 O (var 0) (Syn.shift x)) ⋏
    inst2 W (var 0) (Syn.shift x) * inst2 O (var 0) (Syn.shift x) ≐ Syn.shift K)

ipra_subst row [subst_inst1]
ipra_subst common
ipra_subst positive [Syn.subst_shift,Syn.shift_subst]
ipra_subst valid [Syn.subst_shift,Syn.shift_subst,subst_positive,subst_inst1]
ipra_subst priced [Syn.subst_shift,Syn.shift_subst]

variable {R : PTm 1} {O W : PTm 2} {H x J K i t : PTm n}

theorem at_class (h : Γ ⊢[PRAAx] priced O W J K x) (ht : Γ ⊢[PRAAx] lt t J) :
    Γ ⊢[PRAAx] le one (inst2 O t x) ⋏ inst2 W t x * inst2 O t x ≐ K := by
  ipra_elim h at t with [ht]

theorem body_at (R : PTm 1) (O : PTm 2) (i x : PTm n) :
    inst2 (body R O) i x = row R O (pairT i x) := by
  simp [inst2,body,subst_row]

theorem denominator_at (R : PTm 1) (O : PTm 2) (H : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (denominator R O H) (pairT i x) ≐ common R O (inst1 H x) x := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x] (denominator R O H) ≐ _
  simp only [denominator,subst_common,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [snd_pair] using [subst_common,subst_inst1]

theorem amount_at (O : PTm 2) (D : PTm 1) (t x : PTm n) :
    inst2 (amount O D) t x = quo (inst1 D x) (inst2 O t x) := by
  ipra_eval [amount,subst_inst1]

theorem factor (O : PTm 2) (x : PTm n) (ht : Γ ⊢[PRAAx] lt t J)
    (hp : Γ ⊢[PRAAx] le one (inst2 O t x)) :
    Γ ⊢[PRAAx] dvd (inst2 O t x) (ap2 (prodF O) J x) := by
  let m := monus J (succ t)
  let w := ap2 (prodF O) t x * ap2 (prodF (offB O)) m (pairT (succ t) x)
  refine dvd_of_eq' (Common.pos_of_one_le hp) (w := w) ?_
  refine (congrAp2 (prodF O) (eq_add_of_le ht) (.eqRefl x)).eqTrans
    ((prod_split_at O (succ t) m x).eqTrans ?_)
  unfold w
  ipra_rw [prod_succ]
  unfold inst2
  ipra_ring

theorem at_rank (h : Γ ⊢[PRAAx] valid R O H x) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] positive O (inst1 R (pairT i x)) (pairT i x) := by
  ipra_elim h at i with [hi] using [subst_positive]

theorem row_positive (h : Γ ⊢[PRAAx] valid R O H x) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] le one (inst2 (body R O) i x) := by
  rw [body_at]
  exact prod_one_le_bounded O _ _ (at_rank h hi)

theorem common_positive (h : Γ ⊢[PRAAx] valid R O H x) :
    Γ ⊢[PRAAx] le one (common R O H x) := by
  apply prod_one_le_bounded
  ipra_enter [hi] with [h] using [subst_valid]
  exact row_positive h hi

theorem clears (h : Γ ⊢[PRAAx] valid R O H x) (hi : Γ ⊢[PRAAx] lt i H)
    (ht : Γ ⊢[PRAAx] lt t (inst1 R (pairT i x))) :
    let a := inst2 O t (pairT i x)
    let K := common R O H x
    Γ ⊢[PRAAx] le one a ⋏ quo K a*a ≐ K := by
  intro a K
  have hp : Γ ⊢[PRAAx] le one a := by
    have g := at_rank h hi
    ipra_elim g at t with [ht]
  have r := row_positive h hi
  have v := factor _ _ hi r
  rw [body_at] at v r
  have m := dvd_trans' (Common.pos_of_one_le hp) (Common.pos_of_one_le r) (factor O _ ht hp) v
  exact .andI hp ((mul_comm _ _).eqTrans (eq_of_dvd' (Common.pos_of_one_le hp) m).eqSymm)

theorem at_stage {D : PTm 1} (h : Γ ⊢[PRAAx] valid R O H x) (hi : Γ ⊢[PRAAx] lt i H)
    (e : Γ ⊢[PRAAx] inst1 D (pairT i x) ≐ common R O H x) :
    Γ ⊢[PRAAx] priced O (amount O D) (inst1 R (pairT i x)) (common R O H x) (pairT i x) := by
  ipra_enter [ht] with [h,hi,e] using [subst_valid,subst_common]
  rw [amount_at]
  ipra_rw [e]
  exact clears h hi ht

#print axioms common_positive
#print axioms at_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDenominator
