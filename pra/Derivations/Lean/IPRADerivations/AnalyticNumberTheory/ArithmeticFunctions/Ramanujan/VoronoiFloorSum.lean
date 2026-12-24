import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorAction
import IPRADerivations.Foundations.SignedResidueBlocks
import IPRADerivations.Foundations.SignedDotProduct

/-! # A single sum for the floor moment

On the nonzero representatives the two quotients are the floors at
opposite arguments t/(Nm) and 1−t/(Nm). The filter discards zero.
Grouping the sum by t modulo N gives the dot product with the
individual floor differences. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a N : PTm n}

def floorGap (L c t : PTm n) :=
  ZT.ofNat (quo (t*c) L) - ZT.ofNat (quo (monus L t*c) L)
ipra_subst floorGap [ZT.subst_ofNat,ZT.subst_sub,quo,subst_ap2]

def liftTerm (N m c e p t : PTm n) :=
  ZT.ofNat (keepBit p t * pw t e) * floorGap (N*m) c t
ipra_subst liftTerm [ZT.subst_ofNat,ZT.subst_mul,subst_keepBit,subst_floorGap,pw,subst_ap2]

def flatData (N m c e p z : PTm n) := pairT N (unitData m c e p z)
ipra_subst flatData [subst_pairT,subst_unitData]

def flatRows (y : ZB) : ZB := ZB.bundle (k := 5)
  (liftTerm (var 1) (var 2) (var 3) (var 4) (var 5) (var 0) *
    y.val (rem (var 0) (var 1)) (var 6))

theorem flat_at (y : ZB) (N m c e p z t : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((flatRows y).val t (flatData N m c e p z))
      (liftTerm N m c e p t * y.val (rem t N) z) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 5)
    (liftTerm (var 1) (var 2) (var 3) (var 4) (var 5) (var 0) *
      y.val (rem (var 0) (var 1)) (var 6)) t ![N,m,c,e,p,z]
  rw [ZT.subst_mul,subst_liftTerm,ZB.subst_val] at h
  simp only [rem,subst_ap2,Syn.subst_var,Matrix.cons_val] at h
  exact h

private theorem on_lift (y : ZB) (m c e p z j : PTm n) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] ZT.eq
      ((ZB.residueBody (flatRows y)).val j (pairT a (pairT N (flatData N m c e p z))))
      (y.val a z * diffBody.val j (filterData N m c e a p)) := by
  have hn := Common.pos_of_one_le (le_trans (Common.one_le_succ a) ha)
  have base : Γ ⊢[PRAAx] rem (a+j*N) N ≐ a :=
    ipra_chain [rem_of_eq (congrAdd (.eqRefl a) (mul_comm j N)), Division.rem_add_mul a N j,
      (Division.div_mod_of_lt hn ha).andE₂]
  have term : Γ ⊢[PRAAx] ZT.eq (diffBody.val j (filterData N m c e a p))
      (liftTerm N m c e p (a+j*N)) := diff_at _ _ _ _ _ _ _
  ipra_lc ZT.toZ_eq (ZB.residueBody_at (Γ := Γ) (flatRows y) a N (flatData N m c e p z) j) +
    ZT.toZ_eq (flat_at (Γ := Γ) y N m c e p z (a+j*N)) +
    ZT.toZ Γ (liftTerm N m c e p (a+j*N)) * ZB.toZ_val_congr y base (.eqRefl z) -
    ZT.toZ Γ (y.val a z) * ZT.toZ_eq term

private theorem on_residue (y : ZB) (m c e p z : PTm n) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] ZT.eq ((ZB.dotBody diffRows y).val a (pairT (unitData N m c e p) z))
      ((ZB.residueBody (flatRows y)).sum m (pairT a (pairT N (flatData N m c e p z)))) := by
  have scaled := ZB.toZ_sum_scale (Γ := Γ) (ZB.residueBody (flatRows y)) diffBody (y.val a z)
    m (pairT a (pairT N (flatData N m c e p z))) (filterData N m c e a p) (by
      ipra_enter [_hj] with [ha] using [ZB.subst_val,subst_filterData,subst_pairT,subst_flatData]
      exact on_lift y _ _ _ _ _ _ ha)
  ipra_lc [floorDifference] ZT.toZ_eq (ZB.dot_at (Γ := Γ) diffRows y (unitData N m c e p) z a) +
    ZT.toZ Γ (y.val a z) * ZT.toZ_eq (diff_row (Γ := Γ) N m c e p a) - scaled

theorem regroup_floor (y : ZB) (N m c e p z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((flatRows y).sum (N*m) (flatData N m c e p z))
      (ZB.dot diffRows y N (unitData N m c e p) z) := by
  unfold ZB.dot
  refine ZB.regroup_residues _ _ _ _ _ _ ?_
  ipra_enter [ha] using [subst_pairT,subst_unitData,subst_flatData]
  exact on_residue y _ _ _ _ _ ha

#print axioms subst_floorGap
#print axioms subst_liftTerm
#print axioms subst_flatData
#print axioms flat_at
#print axioms regroup_floor

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
