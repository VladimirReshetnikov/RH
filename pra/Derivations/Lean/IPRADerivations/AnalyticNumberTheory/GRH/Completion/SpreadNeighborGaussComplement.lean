import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSeparation

/-! Turn a list J of retained coordinates and its partial inverse L
into explicit matrix programs. The product SR contributes the
missing coefficient of I−Polar(V) on each saved column. Omitting a
column by giving it address at least r contributes zero there. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Complement where
  L : PTm 2
  J : PTm 2
  V : PTm 2

namespace Complement

def effect (P : Complement) (A : System) (i j x : PTm n) :=
  field A.T (inst1 A.q x) (inst1 A.d x) (inst1 A.f x) (inst1 A.r x)
    (inst2 P.V i x) (inst1 A.z x) j

def residual (P : Complement) (A : System) (i j x : PTm n) :=
  eqb i j + pred (inst1 A.q x)*P.effect A i j x

def rows (P : Complement) (A : System) : PTm 2 :=
  P.residual A (fstT (var 1)) (inst2 P.J (var 0) (sndT (var 1))) (sndT (var 1))

def program (P : Complement) (A : System) : Program :=
  ⟨eqb (inst2 P.L (var 1) (var 2)) (var 0),
    inst2 (P.rows A) (var 1) (pairT (var 0) (var 2)),P.V⟩

ipra_subst effect [subst_field]
ipra_subst residual [subst_effect]

theorem rows_at (P : Complement) (A : System) (i t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (P.rows A) t (pairT i x) ≐ P.residual A i (inst2 P.J t x) x := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT i x] (P.rows A) ≐ _
  simp only [rows,subst_residual,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_residual]

theorem saved (P : Complement) (A : System) (t j x : PTm n) :
    inst3 (P.program A).R t j x = eqb (inst2 P.L j x) t := by
  simp only [program,inst3,subst_eqb,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem restored (P : Complement) (A : System) (i t x : PTm n) :
    inst3 (P.program A).S i t x = inst2 (P.rows A) t (pairT i x) := by
  simp only [program,inst3,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem product (P : Complement) (A : System) (r i j x : PTm n) :
    Γ ⊢[PRAAx] (P.program A).matrix r i j x ≐
      ap2 (sumF (dB (P.rows A))) r (pairT (inst2 P.L j x) (pairT i x)) := by
  apply sum_congr_bounded
  ipra_enter [_ht]
  rw [inst2_dB]
  ipra_rw [Program.matrix_at,fst_pair,snd_pair]
  rw [saved,restored]
  exact mul_comm _ _

theorem kept (P : Complement) (A : System) (r i j x : PTm n)
    (lt : Γ ⊢[PRAAx] lt (inst2 P.L j x) r)
    (e : Γ ⊢[PRAAx] inst2 P.J (inst2 P.L j x) x ≐ j) :
    Γ ⊢[PRAAx] (P.program A).matrix r i j x ≐ P.residual A i j x := by
  refine (P.product A _ _ _ _).eqTrans ((sum_delta _ lt).eqTrans
    ((P.rows_at A _ _ _).eqTrans ?_))
  ipra_rw [e] using [subst_residual]

theorem skipped (P : Complement) (A : System) (r i j x : PTm n)
    (le : Γ ⊢[PRAAx] le r (inst2 P.L j x)) :
    Γ ⊢[PRAAx] (P.program A).matrix r i j x ≐ zero :=
  (P.product A _ _ _ _).eqTrans (sum_delta_zero _ le)

end Complement

#print axioms Complement.kept

#print axioms Complement.skipped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
