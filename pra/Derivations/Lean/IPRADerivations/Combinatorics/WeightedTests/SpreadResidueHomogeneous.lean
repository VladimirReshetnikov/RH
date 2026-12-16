import IPRADerivations.Combinatorics.WeightedTests.SpreadPivotKernel
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueZeroForm

/-! # Modular homogeneity preserves the zero form

The form need only be homogeneous modulo q in its vector argument.
The test vector stays fixed when multiplying that argument by a scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_mul_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueSingular (rank_drop)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def argument (s v k t : PTm n) := pairT s (pairT v (pairT k t))

ipra_subst argument

def homogeneousCell (L : PTm 2) (q k s t v a i : PTm n) :=
  rem (inst2 L i (argument s (scaled q k v a) k t)) q ≐ rem (a*inst2 L i (argument s v k t)) q

def homogeneousAt (L : PTm 2) (q k s t v a : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶ homogeneousCell L
    (Syn.shift q) (Syn.shift k) (Syn.shift s) (Syn.shift t) (Syn.shift v) (Syn.shift a) (var 0))

def homogeneousVector (L : PTm 2) (q k s t v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶ homogeneousAt L (Syn.shift q) (Syn.shift k)
    (Syn.shift s) (Syn.shift t) (Syn.shift v) (var 0))

def homogeneousRow (L : PTm 2) (q k s t : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶ homogeneousVector L
    (Syn.shift q) (Syn.shift k) (Syn.shift s) (Syn.shift t) (var 0))

def homogeneous (L : PTm 2) (G q k t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ homogeneousRow L
    (Syn.shift q) (Syn.shift k) (var 0) (Syn.shift t))

ipra_subst homogeneousCell
ipra_subst homogeneousAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst homogeneousVector [Syn.shift_subst,Syn.subst_shift]
ipra_subst homogeneousRow [Syn.shift_subst,Syn.subst_shift]
ipra_subst homogeneous [Syn.shift_subst,Syn.subst_shift]

theorem scaled_zero {L : PTm 2} {q k s t v a : PTm n}
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] homogeneousAt L q k s t v a)
    (z : Γ ⊢[PRAAx] zeroForm L (pw q k) q (argument s v k t)) :
    Γ ⊢[PRAAx] zeroForm L (pw q k) q (argument s (scaled q k v a) k t) := by
  unfold zeroForm
  ipra_enter [hi] with [hq] using [subst_inst2,subst_argument,subst_scaled]
  have e := h.allOpen.wk.impE hi
  have rows := z.allOpen
  simp only [Syn.shift,subst_ap2,subst_argument] at rows
  have r := rows.wk.impE hi
  refine e.eqTrans ((rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _)
    (r.eqTrans (rem_zero _).eqSymm)).eqTrans ?_)
  exact (congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _)

#print axioms scaled_zero

theorem scaled_mono {L Q : PTm 2} {q k s t v a : PTm n}
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] homogeneousAt L q k s t v a) :
    Γ ⊢[PRAAx] le (inst2 (zeroKernel L Q) s (pairT v (pairT k t)))
      (inst2 (zeroKernel L Q) s (pairT (scaled q k v a) (pairT k t))) := by
  have before := zeroKernel_one (Γ := Γ) L Q s v k t
  have after := zeroKernel_one (Γ := Γ) L Q s (scaled q k v a) k t
  dsimp only at before after
  ipra_rw [read] at before using [subst_zeroForm]
  ipra_rw [read] at after using [subst_zeroForm,subst_scaled]
  ipra_rcases zeroKernel_bit L Q s (pairT v (pairT k t)) as e | e with [hq,h,before,after]
  · exact le_congr e.eqSymm (.eqRefl _) (zero_le _)
  have z := scaled_zero hq h (before.andE₁.impE e)
  exact le_congr e.eqSymm (after.andE₂.impE z).eqSymm (le_refl one)

private theorem stable_vector {L Q : PTm 2} {q k s t v : PTm n}
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] homogeneousVector L q k s t v) :
    Γ ⊢[PRAAx] stableVector (zeroKernel L Q) q k s (pairT k t) v := by
  unfold stableVector
  ipra_enter [ha] with [read,hq] using [subst_scaled,subst_inst2]
  exact scaled_mono read hq (h.allOpen.wk.impE ha)

private theorem stable_row {L Q : PTm 2} {q k s t : PTm n}
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] homogeneousRow L q k s t) :
    Γ ⊢[PRAAx] stable (zeroKernel L Q) q k s (pairT k t) := by
  unfold stable
  ipra_enter [hv] with [read,hq] using [subst_stableVector,subst_inst2]
  exact stable_vector read hq (h.allOpen.wk.impE hv)

theorem homogeneous_stable {L Q : PTm 2} {G q k t : PTm n}
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] homogeneous L G q k t) :
    Γ ⊢[PRAAx] stableRows (zeroKernel L Q) G q k (pairT k t) := by
  unfold stableRows
  ipra_enter [hs] with [read,hq] using [subst_stable,subst_inst2]
  exact stable_row read hq (h.allOpen.wk.impE hs)

theorem homogeneous_drop {L Q : PTm 2} {G q k t : PTm n}
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] homogeneous L G q k t) :
    let K := zeroKernel L Q
    Γ ⊢[PRAAx] rank_drop K (bad K Q) G (pw q k) q (pairT k t) :=
  searched_drop read hq (homogeneous_stable read hq h)

#print axioms homogeneous_stable
#print axioms homogeneous_drop

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
