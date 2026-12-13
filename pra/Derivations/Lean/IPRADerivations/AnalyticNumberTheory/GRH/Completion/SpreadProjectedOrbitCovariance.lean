import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCoisometryComposition

/-! Derive the amplitude blocks from right equivariance of the original packet on subgroup elements. The address program indexes inverse translates, so taking adjoints gives a left action on the Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadInducedAction (coisometry subst_coisometry)
open SpreadCoisometryComposition (frame_adjoint)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (same subst_same star reverse_product assoc post chain)
open SpreadOrthogonalProjector (gram adjoint subst_adjoint subst_gram)
open SpreadTranslatedTable (translate subst_translate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cross (X Y M d : PTm n) := rightMap (adjoint X M d) Y d M d
ipra_subst cross

theorem equivariant (X Y V M d : PTm n)
    (e : Γ ⊢[PRAAx] same X (rightMap Y V M d d) M d) :
    Γ ⊢[PRAAx] same (cross X Y M d) (rightMap (adjoint V d d) (gram Y M d) d d d) d d :=
  chain (post Y d (chain (star e) (reverse_product Y V M d d)))
    (assoc (adjoint V d d) (adjoint Y M d) Y d d M d)

def amplitudes (S : PTm 3) (index : PTm 2) : PTm 2 :=
  let M := fstT (var 1)
  let d := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  cross (translate S M d (inst2 index (var 0) y) y) (translate S M d zero y) M d

def principal (V : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  adjoint (inst2 V (var 0) (sndT (var 1))) d d

def packet (M d y : PTm n) := pairT M (pairT d y)
ipra_subst packet

theorem amplitude_at (S : PTm 3) (index : PTm 2) (M d y g : PTm n) :
    Γ ⊢[PRAAx] inst2 (amplitudes S index) g (packet M d y) ≐
      cross (translate S M d (inst2 index g y) y) (translate S M d zero y) M d := by
  change Γ ⊢[PRAAx] Syn.subst ![g,packet M d y] (amplitudes S index) ≐ _
  simp only [amplitudes,packet,subst_cross,subst_translate,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_cross,subst_translate,subst_inst2]
  simp only [show Syn.subst ![g,pairT M (pairT d y)] (zero : PTm 2) = zero by simp]
  exact Prf.eqRefl _

theorem principal_at (V : PTm 2) (d z g : PTm n) :
    Γ ⊢[PRAAx] inst2 (principal V) g (pairT d z) ≐ adjoint (inst2 V g z) d d := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT d z] (principal V) ≐ _
  simp only [principal,subst_adjoint,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_adjoint,subst_inst2]

def covariance (S : PTm 3) (index V : PTm 2) (M d y z g : PTm n) :=
  let X := translate S M d (inst2 index g y) y
  let Y := translate S M d zero y
  let W := inst2 V g z
  coisometry W d d ⋏ same X (rightMap Y W M d d) M d
ipra_subst covariance

def subgroup (S : PTm 3) (index V : PTm 2) (M J d y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift J) ⟶
    covariance S index V (Syn.shift M) (Syn.shift d) (Syn.shift y) (Syn.shift z) (var 0))
ipra_subst subgroup [Syn.subst_shift,Syn.shift_subst]

theorem blocks_of_subgroup (S : PTm 3) (index V : PTm 2) (M J d y z : PTm n)
    (h : Γ ⊢[PRAAx] subgroup S index V M J d y z) :
    Γ ⊢[PRAAx] blocks (amplitudes S index) (principal V) (gram (translate S M d zero y) M d)
      J d (packet M d y) (pairT d z) := by
  unfold blocks
  ipra_enter [hg] using [subst_isometry,subst_same,subst_packet,subst_rightMap,
    subst_translate,subst_gram,subst_inst2]
  have e := h.allOpen.wk.impE hg
  ipra_rw [principal_at V,amplitude_at S index] using [subst_isometry,subst_same,subst_rightMap]
  exact .andI (frame_adjoint e.andE₁) (equivariant _ _ _ _ _ e.andE₂)

#print axioms equivariant
#print axioms amplitude_at
#print axioms principal_at
#print axioms blocks_of_subgroup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
