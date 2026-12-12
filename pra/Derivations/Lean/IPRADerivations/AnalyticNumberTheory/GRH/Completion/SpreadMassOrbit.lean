import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassTransports

/-! The one-sided marked-orbit estimate. Source classes have lower
rank. A marked ambient class maps to its complement, and transport
codes witness that different marks of that type consume disjoint
copies of its automorphism group. Surjectivity is unnecessary. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassOrbit

open_ipra
open SpreadMassFibers (count total count_at partition covers spike_le)
open SpreadMassTransports (transports fiber)
open SpreadResidueKernel (spike spike_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Classes where
  source : PTm 2
  ambient : PTm 2
  sourceOrder : PTm 2
  ambientOrder : PTm 2
  marks : PTm 2
  owner : PTm 2
  tag : PTm 2
  forward : PTm 2
  back : PTm 2

def cell (C : Classes) (t j x : PTm n) :=
  inst2 C.ambient t x * count C.tag (inst2 C.marks t x) j (pairT t x)

def test (C : Classes) (t j x : PTm n) :=
  le one (inst2 C.sourceOrder j x) ⋏
  (inst2 C.ambient t x*inst2 C.ambientOrder t x ≐ inst2 C.source j x*inst2 C.sourceOrder j x) ⋏
  transports C.tag C.forward C.back (inst2 C.sourceOrder j x) (inst2 C.ambientOrder t x)
    (inst2 C.marks t x) j (inst2 C.owner j x) t (pairT t x) (pairT j (pairT t x))

def labels (C : Classes) (N J x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ covers C.tag (inst2 C.marks (var 0) (Syn.shift x))
    (Syn.shift J) (pairT (var 0) (Syn.shift x)))

def casesAt (C : Classes) (N j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ test C (var 0) (Syn.shift j) (Syn.shift x))

def valid (C : Classes) (N J x : PTm n) :=
  labels C N J x ⋏ Fm.all (lt (var 0) (Syn.shift J) ⟶
    casesAt C (Syn.shift N) (var 0) (Syn.shift x))

def matrix (C : Classes) : PTm 3 := cell C (var 0) (var 1) (var 2)

def marked (C : Classes) : PTm 2 :=
  inst2 C.ambient (var 0) (var 1)*inst2 C.marks (var 0) (var 1)

def mass (A : PTm 2) (N x : PTm n) := ap2 (sumF A) N x

ipra_subst cell [SpreadMassFibers.subst_count]
ipra_subst test [SpreadMassTransports.subst_transports]
ipra_subst labels [SpreadMassFibers.subst_covers,Syn.subst_shift,Syn.shift_subst]
ipra_subst casesAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst valid [Syn.subst_shift,Syn.shift_subst]
ipra_subst mass

theorem matrix_at (C : Classes) (t j x : PTm n) :
    inst3 (matrix C) t j x = cell C t j x := by
  change Syn.subst ![t,j,x] (matrix C) = _
  simp only [matrix,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem marked_at (C : Classes) (t x : PTm n) :
    inst2 (marked C) t x = inst2 C.ambient t x*inst2 C.marks t x := by
  change Syn.subst ![t,x] (marked C) = _
  simp only [marked,PTm.subst_mul,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem cell_le (C : Classes) (t j x : PTm n) (h : Γ ⊢[PRAAx] test C t j x) :
    Γ ⊢[PRAAx] le (cell C t j x) (inst2 C.source j x*eqb (inst2 C.owner j x) t) := by
  unfold test at h
  ipra_rcases h as ⟨pos,common,code⟩
  have cap := fiber _ _ _ _ _ _ _ _ _ _ _ code
  apply Common.mul_cancel_le pos
  unfold cell
  refine le_congr (by ipra_ring) ?_ (mul_le_mul_left (inst2 C.ambient t x) cap)
  exact (show Γ ⊢[PRAAx] _ ≐ inst2 C.ambient t x*inst2 C.ambientOrder t x*eqb (inst2 C.owner j x) t
    from by ipra_ring).eqTrans ((congrMul common (.eqRefl _)).eqTrans (by ipra_ring))

theorem column_le (C : Classes) (N j x : PTm n)
    (h : Γ ⊢[PRAAx] casesAt C N j x) :
    Γ ⊢[PRAAx] le (inst2 (pB (matrix C)) j (pairT N x)) (inst2 C.source j x) := by
  ipra_rw [pB_at _ _ _ _]
  refine le_trans ?_ (le_congr (.eqRefl _) (Common.mul_one_right _)
    (mul_le_mul_left (inst2 C.source j x) (spike_le (inst2 C.owner j x) N)))
  ipra_sum_lin on N [ht]
  rw [inst2_colB,matrix_at,spike_at]
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_cell]
  exact cell_le _ _ _ _ (h.allOpen.wk.impE ht)

theorem row_eq (C : Classes) (J t x : PTm n)
    (h : Γ ⊢[PRAAx] covers C.tag (inst2 C.marks t x) J (pairT t x)) :
    Γ ⊢[PRAAx] inst2 (oB (matrix C)) t (pairT J x) ≐ inst2 (marked C) t x := by
  rw [marked_at]
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl _) (partition _ _ _ _ h)))
  unfold total
  ipra_sum_lin on J [_hj]
  rw [inst2_rowB,matrix_at]
  ipra_rw [fst_pair _ _,snd_pair _ _,count_at] using [subst_cell]

theorem double_count (C : Classes) (N J x : PTm n)
    (h : Γ ⊢[PRAAx] valid C N J x) :
    Γ ⊢[PRAAx] le (mass (marked C) N x) (mass C.source J x) := by
  have e : Γ ⊢[PRAAx] ap2 (sumF (oB (matrix C))) N (pairT J x) ≐ mass (marked C) N x := by
    apply sum_congr_bounded
    ipra_enter [ht]
    exact row_eq _ _ _ _ (h.andE₁.allOpen.wk.impE ht)
  refine le_congr ((fubini (matrix C) N J x).eqSymm.eqTrans e) (.eqRefl _) ?_
  unfold mass
  ipra_sum_lin on J [hj]
  exact column_le _ _ _ _ (h.andE₂.allOpen.wk.impE hj)

#print axioms double_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassOrbit
