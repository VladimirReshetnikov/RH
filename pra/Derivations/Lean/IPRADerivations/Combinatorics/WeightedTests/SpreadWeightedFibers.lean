import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers

/-! # Partitioning a finite weighted sum by labels

Exchange the sum over labels with the sum over inputs. Each input
contributes its weight once at its assigned label. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def incidence (tag W : PTm 2) : PTm 3 :=
  eqb (inst2 tag (var 0) (fstT (var 2))) (var 1) * inst2 W (var 0) (sndT (var 2))

def cell (tag W : PTm 2) := colB (incidence tag W)

def mass (tag W : PTm 2) (N j z x : PTm n) :=
  ap2 (sumF (cell tag W)) N (pairT j (pairT z x))

def body (tag W : PTm 2) := pB (incidence tag W)

ipra_subst mass

theorem incidence_at (tag W : PTm 2) (i j y : PTm n) :
    inst3 (incidence tag W) i j y = eqb (inst2 tag i (fstT y)) j * inst2 W i (sndT y) := by
  change Syn.subst ![i,j,y] (incidence tag W) = _
  simp only [incidence,PTm.subst_mul,subst_eqb,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

theorem cell_at (tag W : PTm 2) (i j z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (cell tag W) i (pairT j (pairT z x)) ≐ eqb (inst2 tag i z) j * inst2 W i x := by
  rw [cell,inst2_colB,incidence_at]
  ipra_pair_simp using [subst_inst2,subst_eqb]

theorem body_at (tag W : PTm 2) (N j z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body tag W) j (pairT N (pairT z x)) ≐ mass tag W N j z x :=
  pB_at _ _ _ _

theorem row_at (tag W : PTm 2) (J i z x : PTm n) (h : Γ ⊢[PRAAx] lt (inst2 tag i z) J) :
    Γ ⊢[PRAAx] inst2 (oB (incidence tag W)) i (pairT J (pairT z x)) ≐ inst2 W i x := by
  refine (oB_at _ _ _ _).eqTrans ?_
  have delta := sum_delta (var 1 : PTm 2) (x := inst2 W i x) h
  rw [show ∀ a b : PTm n, inst2 (var 1 : PTm 2) a b = b by simp [inst2]] at delta
  refine Prf.eqTrans ?_ delta
  apply sum_congr_bounded
  ipra_enter [_hj]
  rw [inst2_rowB,incidence_at,inst2_dB,
    show ∀ a b : PTm (n+1), inst2 (var 1 : PTm 2) a b = b by simp [inst2]]
  ipra_pair_simp using [subst_inst2,subst_eqb]

theorem partition (tag W : PTm 2) (N J z x : PTm n) (h : Γ ⊢[PRAAx] covers tag N J z) :
    Γ ⊢[PRAAx] ap2 (sumF (body tag W)) J (pairT N (pairT z x)) ≐ ap2 (sumF W) N x := by
  refine (fubini (incidence tag W) N J (pairT z x)).eqSymm.eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [hi]
  exact row_at _ _ _ _ _ _ (h.allOpen.wk.impE hi)

#print axioms cell_at
#print axioms body_at
#print axioms partition

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
