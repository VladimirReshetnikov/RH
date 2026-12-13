import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDisplacementSnapshot
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-! The actual signed CM displacement is a native Gaussian point
name. The clock is paid by the vertical numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open ComplexLogarithmRemainder (subst_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (regular exponent)
open GaussianNameArithmetic (recode_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (subst_ofGaussian ofGaussian_canonical canonical_unique)
open TerminalVacuumJacobiDisplacementSnapshot (snapshot_close)
open TerminalVacuumJacobiSignedGeometry (displacement displacementNumerator realCoordinate)
open TerminalVacuumJacobiSnapshotWindow (subst_root)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

ipra_subst realCoordinate [ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat]
ipra_subst displacementNumerator [ZT.subst_mul,ZT.subst_ofNat]
ipra_subst displacement

def data (d N : PTm n) (u v : ZT n) :=
  pairT (pairT d N) (pairT (pairT u.pos u.neg) (pairT v.pos v.neg))

@[simp] theorem subst_data {m : ℕ} (σ : Fin n → PTm m) (d N : PTm n) (u v : ZT n) :
    Syn.subst σ (data d N u v) = data (Syn.subst σ d) (Syn.subst σ N) (u.subst σ) (v.subst σ) := by
  simp only [data,subst_pairT,ZT.subst]

private def fromData (j x : PTm n) :=
  let dN := fstT x
  let u := fstT (sndT x)
  let v := sndT (sndT x)
  displacement (fstT dN) j (sndT dN) ⟨fstT u,sndT u⟩ ⟨fstT v,sndT v⟩

ipra_subst fromData [ZT.subst]

def rawF : PR 2 := PTm.toPR (fromData (var 0) (var 1) : PTm 2)

theorem raw_at (j d N : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] ap2 rawF j (data d N u v) ≐ displacement d j N u v := by
  let x := data d N u v
  have read : Γ ⊢[PRAAx] ap2 rawF j x ≐ fromData j x := by
    simpa only [rawF,ap2,subst_fromData,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (toPR_eq (Γ := Γ) (fromData (var 0) (var 1) : PTm 2) ![j,x])
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx] displacement (fstT (fstT x)) j (sndT (fstT x))
    ⟨fstT (fstT (sndT x)),sndT (fstT (sndT x))⟩ ⟨fstT (sndT (sndT x)),sndT (sndT (sndT x))⟩ ≐ _
  ipra_congr (displacement (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ : PTm 7)
    with [(by ipra_pair_simp using [x,data]),.eqRefl _,
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),
      (by ipra_pair_simp using [x,data])] using [subst_displacement,ZT.subst]

def nameF : PR 2 := GaussianFastValueCut.nameF rawF
def nameData (d N : PTm n) (u v : ZT n) := GaussianFastValueCut.nameData (zabs v) (data d N u v)
def snapshot (j : PTm n) (v : ZT n) := exponent (zabs v) j

ipra_subst nameData [subst_zabs]
ipra_subst snapshot [subst_zabs]

private theorem raw_regular (d N : PTm n) (u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] regular rawF (zabs v) (data d N u v) := by
  unfold regular
  ipra_enter with [hN] using [subst_data]
  let sh := fun (t : PTm n) => Syn.shift (Syn.shift t)
  let w := fun (z : ZT n) => (z.subst (fun i => var i.succ)).subst (fun i => var i.succ)
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  let P := zabs (w v)*(unit s+unit t)
  let Q := unit s*unit t
  have hQ := Common.one_le_mul _ _ (unit_positive s) (unit_positive t)
    (Γ := List.map (Fm.shift ∘ Fm.shift) Γ)
  have agree := snapshot_close (sh d) s t (sh N) (w u) (w v) hN
  have pay := mul_le_mul_left (P*Q) hN
  have fit := le_congr (Common.mul_one_right (P*Q)) (by ipra_ring : _ ⊢[PRAAx] P*Q*sh N ≐ P*(sh N*Q)) pay
  exact distance_congr (raw_at s (sh d) (sh N) (w u) (w v)).eqSymm
    (raw_at t (sh d) (sh N) (w u) (w v)).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hN hQ) hQ fit agree)

theorem point_name (d N : PTm n) (u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN nameF (nameData d N u v) :=
  GaussianFastValueCut.name_fast rawF _ _ (raw_regular d N u v hN)

/-- The native name reads the original displacement exactly at its
computed snapshot. Canonicalization agrees with the original value. -/
theorem name_at (j d N : PTm n) (u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ap2 nameF j (nameData d N u v) ≐ displacement d (snapshot j v) N u v := by
  let V := displacement d (snapshot j v) N u v
  have hz : Γ ⊢[PRAAx] le one (N*(two*unit (snapshot j v))) :=
    Common.one_le_mul _ _ hN (Common.one_le_mul _ _ Common.one_le_two (unit_positive _))
  have can := ofGaussian_canonical (displacementNumerator d (snapshot j v) u v) _ hz
  have eq : Γ ⊢[PRAAx] GaussianFastValueCut.recode V ≐ V :=
    canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical V) can
      (GaussianRationalL1.raw_den_positive V) (GaussianFastValueCut.recode_represents V) (GaussianRationalL1.raw_represents V)
  exact (GaussianFastValueCut.name_at rawF (zabs v) (data d N u v) j).eqTrans
    ((recode_congr (raw_at (snapshot j v) d N u v)).eqTrans eq)

theorem snapshot_late (j : PTm n) (v : ZT n) : Γ ⊢[PRAAx] le j (snapshot j v) := le_add_right _ _

#print axioms point_name
#print axioms name_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementName
