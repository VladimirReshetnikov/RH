import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussOrbit

/-! Reduce a mean over q^d residues to one-dimensional translates
of the same table. A nonunit slope may repeat values in its cycle.
All q positions are retained, so there is no coprimality premise. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def cycleBody (F : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  inst2 F (rem (fstT b+var 0*sndT a) (fstT a)) (sndT b)

def cycle (F : PTm 2) (q α a y : PTm n) := ap2 (sumF (cycleBody F)) q (orbitData q α a y)

def balanced (F G : PTm 2) (q α H y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    le (cycle F (Syn.shift q) (Syn.shift α) (var 0) (Syn.shift y))
      (cycle G (Syn.shift q) (Syn.shift α) (var 0) (Syn.shift y)+Syn.shift q*Syn.shift H))

def rectangle (I F : PTm 2) (q d α x y : PTm n) :=
  ap2 (sumF (oB (table I F))) (pw q d) (pairT q (orbitData q α x y))

ipra_subst cycle [subst_orbitData]
ipra_subst balanced [subst_cycle,Syn.subst_shift,Syn.shift_subst]
ipra_subst rectangle [subst_orbitData]

theorem cycle_at (F : PTm 2) (q α a j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (cycleBody F) j (orbitData q α a y) ≐ inst2 F (rem (a+j*α) q) y := by
  change Γ ⊢[PRAAx] Syn.subst ![j,orbitData q α a y] (cycleBody F) ≐ _
  simp only [cycleBody,orbitData,subst_inst2,subst_ap2,PTm.subst_add,PTm.subst_mul,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair]

theorem row_cycle (I F : PTm 2) (q α i x y : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] inst2 (oB (table I F)) i (pairT q (orbitData q α x y)) ≐
      cycle F q α (rem (inst2 I i x) q) y := by
  refine (oB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hj] with [hq] using [subst_orbitData]
  rw [inst2_rowB]
  refine (congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    ((table_at I F _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (cycle_at F _ _ _ _ _).eqSymm))
  have p := Common.pos_of_two_le hq
  exact congrInst2 F (rem_add_congr p (rem_rem' _ p).eqSymm (.eqRefl _)) (.eqRefl _)

theorem rectangle_columns (I F : PTm 2) (q d u α x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] slope I q d u α x) :
    Γ ⊢[PRAAx] rectangle I F q d α x y ≐ q*column I F q d α zero x y := by
  refine (fubini (table I F) _ _ _).eqTrans (SumTactics.sum_const_of _ _ _ _ ?_)
  ipra_enter [_hj] with [hq,h] using [subst_slope,subst_orbitData,subst_column]
  exact (pB_at _ _ _ _).eqTrans (columns_equal _ _ _ _ _ _ _ _ _ hq h)

private theorem row_bound (I F G : PTm 2) (q α i H x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (b : Γ ⊢[PRAAx] balanced F G q α H y) :
    Γ ⊢[PRAAx] le (inst2 (oB (table I F)) i (pairT q (orbitData q α x y)))
      (inst2 (oB (table I G)) i (pairT q (orbitData q α x y))+q*H) := by
  refine le_congr (row_cycle _ _ _ _ _ _ _ hq).eqSymm
    (congrAdd (row_cycle _ _ _ _ _ _ _ hq).eqSymm (.eqRefl _)) ?_
  have hi : Γ ⊢[PRAAx] lt (rem (inst2 I i x) q) q := (div_mod_at (Common.pos_of_two_le hq)).andE₂
  ipra_elim b at (rem (inst2 I i x) q) with [hi] using [balanced,subst_cycle]

private theorem rectangle_bound (I F G : PTm 2) (q N α H x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (b : Γ ⊢[PRAAx] balanced F G q α H y) :
    Γ ⊢[PRAAx] le (ap2 (sumF (oB (table I F))) N (pairT q (orbitData q α x y)))
      (ap2 (sumF (oB (table I G))) N (pairT q (orbitData q α x y))+N*(q*H)) := by
  ipra_sum_lin on N [_hi] with [hq,b] using [subst_balanced,subst_orbitData]
  exact row_bound _ _ _ _ _ _ _ _ _ hq b

theorem mean (I F G : PTm 2) (q d u α H x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] slope I q d u α x) (b : Γ ⊢[PRAAx] balanced F G q α H y) :
    Γ ⊢[PRAAx] le (column I F q d α zero x y) (column I G q d α zero x y+pw q d*H) := by
  apply Common.mul_cancel_le (le_trans Common.one_le_two hq)
  have r := rectangle_columns I G q d u α x y hq h
  refine le_congr (rectangle_columns I F q d u α x y hq h) ?_
    (rectangle_bound I F G q (pw q d) α H x y hq b)
  exact (congrAdd r (.eqRefl _)).eqTrans (by ipra_ring)

#print axioms mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
