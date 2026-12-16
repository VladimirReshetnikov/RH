import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueShift

/-! # Deciding when a finite modular form vanishes identically

Sum the reduced values as natural numbers. This sum vanishes exactly
when each value is zero, including on an empty domain. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def residueRow (L : PTm 2) : PTm 2 :=
  rem (inst2 L (var 0) (sndT (var 1))) (fstT (var 1))

private theorem residue_at (L : PTm 2) (i q u : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueRow L) i (pairT q u) ≐ rem (inst2 L i u) q := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT q u] (residueRow L) ≐ _
  simp only [residueRow,subst_ap2,subst_inst2,subst_sndT,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 remF (congrInst2 L (.eqRefl _) (snd_pair _ _)) (fst_pair _ _)

private def residueTotal (L : PTm 2) (M q u : PTm n) :=
  ap2 (sumF (residueRow L)) M (pairT q u)

ipra_subst residueTotal

private theorem total_of_zero {L : PTm 2} {M q u : PTm n} (h : Γ ⊢[PRAAx] zeroForm L M q u) :
    Γ ⊢[PRAAx] residueTotal L M q u ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hi]
  exact (residue_at _ _ _ _).eqTrans (h.allOpen.wk.impE hi)

private theorem zero_of_total {L : PTm 2} {M q u : PTm n}
    (h : Γ ⊢[PRAAx] residueTotal L M q u ≐ zero) : Γ ⊢[PRAAx] zeroForm L M q u := by
  unfold zeroForm
  ipra_enter [hi] with [h] using [subst_residueTotal]
  exact (residue_at _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ h hi)

def zeroKernel (L Q : PTm 2) : PTm 2 :=
  let kt := sndT (var 1)
  let q := inst2 Q zero (sndT kt)
  eqb (residueTotal L (pw q (fstT kt)) q (pairT (var 0) (var 1))) zero

theorem zeroKernel_bit (L Q : PTm 2) (s z : PTm n) :
    Γ ⊢[PRAAx] (inst2 (zeroKernel L Q) s z ≐ zero) ⋎ (inst2 (zeroKernel L Q) s z ≐ one) := by
  unfold zeroKernel inst2
  rw [subst_eqb,PTm.subst_zero]
  exact Common.eqb_zero_or_one _ _

theorem zeroKernel_le_one (L Q : PTm 2) (s z : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (zeroKernel L Q) s z) one := by
  unfold zeroKernel inst2
  rw [subst_eqb]
  exact Common.eqb_le_one _ _

private theorem zeroKernel_at (L Q : PTm 2) (s j k t : PTm n) :
    let q := inst2 Q zero t
    let z := pairT j (pairT k t)
    Γ ⊢[PRAAx] inst2 (zeroKernel L Q) s z ≐
      eqb (residueTotal L (pw q k) q (pairT s z)) zero := by
  intro q z
  change Γ ⊢[PRAAx] Syn.subst ![s,z] (zeroKernel L Q) ≐ _
  simp only [zeroKernel,subst_eqb,subst_residueTotal,subst_ap2,subst_inst2,subst_pairT,
    subst_sndT,subst_fstT,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [q,z,subst_eqb,subst_residueTotal,subst_ap2,subst_inst2,subst_pairT]

theorem zeroKernel_one (L Q : PTm 2) (s j k t : PTm n) :
    let q := inst2 Q zero t
    let z := pairT j (pairT k t)
    let P := zeroForm L (pw q k) q (pairT s z)
    Γ ⊢[PRAAx] ((inst2 (zeroKernel L Q) s z ≐ one) ⟶ P) ⋏
      (P ⟶ inst2 (zeroKernel L Q) s z ≐ one) := by
  have e := zeroKernel_at (Γ := Γ) L Q s j k t
  exact .andI (.impI (zero_of_total (Common.eq_of_eqb (e.wk.eqSymm.eqTrans .hyp0))))
    (.impI (e.wk.eqTrans (eqb_of_eq (total_of_zero .hyp0))))

theorem zeroKernel_zero (L Q : PTm 2) (s j k t : PTm n) :
    let q := inst2 Q zero t
    let z := pairT j (pairT k t)
    let P := zeroForm L (pw q k) q (pairT s z)
    Γ ⊢[PRAAx] ((inst2 (zeroKernel L Q) s z ≐ zero) ⟶ neg P) ⋏
      (neg P ⟶ inst2 (zeroKernel L Q) s z ≐ zero) := by
  intro q z P
  have iff := zeroKernel_one (Γ := Γ) L Q s j k t
  refine .andI (.impI (.impI ?_)) (.impI ?_)
  · exact succ_ne_zero' _ ((iff.andE₂.wk.wk.impE .hyp0).eqSymm.eqTrans .hyp1)
  · refine (zeroKernel_at _ _ _ _ _ _).eqTrans (eqb_of_ne (.impI ?_))
    exact (show _ :: neg P :: Γ ⊢[PRAAx] neg P from .hyp1).impE (zero_of_total .hyp0)

/-- Read the modulus from the payload shared by every test vector and row. -/
def formModulus (Q : PTm 2) : PTm 2 := inst2 Q zero (sndT (sndT (sndT (var 1))))

theorem formModulus_at (Q : PTm 2) (s j k t : PTm n) :
    Γ ⊢[PRAAx] inst2 (formModulus Q) zero (pairT s (pairT j (pairT k t))) ≐ inst2 Q zero t := by
  change Γ ⊢[PRAAx] Syn.subst ![zero,pairT s (pairT j (pairT k t))] (formModulus Q) ≐ _
  simp only [formModulus,subst_inst2,subst_sndT,Syn.subst_var,PTm.subst_zero,Matrix.cons_val_one]
  exact congrInst2 Q (.eqRefl _) ((snd_pair s (pairT j (pairT k t))).sndE.sndE)

def directionAt (A : PTm 3) (L Q p inv : PTm 2) (s j k t : PTm n) :=
  let q := inst2 Q zero t
  let u := pairT s (pairT j (pairT k t))
  detects (colB A) L (pw q k) q u ⋏
    (neg (zeroForm L (pw q k) q u) ⟶ unitDirection L p inv (pw q k) q u)

def directions (A : PTm 3) (L Q p inv : PTm 2) (G j k t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ directionAt A L Q p inv
    (var 0) (Syn.shift j) (Syn.shift k) (Syn.shift t))

ipra_subst directionAt
ipra_subst directions [Syn.subst_shift,Syn.shift_subst]

theorem formData_of_direction {A : PTm 3} {L Q p inv : PTm 2} {s j k t : PTm n}
    (h : Γ ⊢[PRAAx] directionAt A L Q p inv s j k t) :
    let q := inst2 Q zero t
    Γ ⊢[PRAAx] formData A (zeroKernel L Q) L (formModulus Q) p inv
      (pw q k) q s (pairT j (pairT k t)) := by
  have e := zeroKernel_zero (Γ := Γ) L Q s j k t
  have f := zeroKernel_one (Γ := Γ) L Q s j k t
  refine .andI h.andE₁ ((zeroKernel_bit L Q s (pairT j (pairT k t))).orE ?_ ?_)
  · exact .orI₂ (.andI .hyp0 (.andI (formModulus_at _ _ _ _ _)
      (h.andE₂.wk.impE (e.andE₁.wk.impE .hyp0))))
  · exact .orI₁ (.andI .hyp0 (f.andE₁.wk.impE .hyp0))

theorem formFamily_of_directions {A : PTm 3} {L Q p inv : PTm 2} {G j k t : PTm n}
    (h : Γ ⊢[PRAAx] directions A L Q p inv G j k t) :
    let q := inst2 Q zero t
    Γ ⊢[PRAAx] formFamily A (zeroKernel L Q) L (formModulus Q) p inv
      G (pw q k) q (pairT j (pairT k t)) := by
  intro q
  unfold q formFamily
  ipra_enter [hs] using [subst_formData,subst_inst2,subst_ap2]
  exact formData_of_direction (h.allOpen.wk.impE hs)

#print axioms formFamily_of_directions
#print axioms zeroKernel_one
#print axioms zeroKernel_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests
