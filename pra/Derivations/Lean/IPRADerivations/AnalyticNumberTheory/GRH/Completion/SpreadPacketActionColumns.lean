import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionAmbient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitCovariance

/-! A subgroup permutation of the source can be checked on the original packet addresses, before projection or any Gaussian arithmetic. A pair of inverse label maps supplies the source coisometry. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadRestriction (inclusion subst_inclusion image select subst_select)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadMatrixTrace (same subst_same)
open SpreadTranslatedTable (translate subst_translate)
open SpreadInducedAction (coisometry subst_coisometry)
open SpreadProjectedOrbit (covariance)
open TerminalLatticeSample (packetProgram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceOperator (v : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  adjoint (select v d d (pairT (var 0) (sndT (var 1)))) d d

def addressRow (P : PTm 3) (r v : PTm 2) (d h g y i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d) ⟶
    inst3 P (inst2 r (Syn.shift i) (pairT (Syn.shift h) (Syn.shift y))) (var 0) (Syn.shift y) ≐
    inst3 P (Syn.shift i) (inst2 v (var 0) (pairT (Syn.shift g) (Syn.shift y))) (Syn.shift y))

def addresses (P : PTm 3) (r v : PTm 2) (C d h g y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ addressRow P r v (Syn.shift d) (Syn.shift h) (Syn.shift g)
    (Syn.shift y) (var 0))
ipra_subst addressRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst addresses [Syn.subst_shift,Syn.shift_subst]

theorem source_at (v : PTm 2) (d g y : PTm n) :
    Γ ⊢[PRAAx] inst2 (sourceOperator v) g (pairT d y) ≐ adjoint (select v d d (pairT g y)) d d := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT d y] (sourceOperator v) ≐ _
  simp only [sourceOperator,subst_adjoint,subst_select,subst_fstT,subst_sndT,
    subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_adjoint,subst_select]

theorem address_at (P : PTm 3) (r v : PTm 2) (C d h g y i j : PTm n)
    (a : Γ ⊢[PRAAx] neutral r C y) (e : Γ ⊢[PRAAx] addresses P r v C d h g y)
    (hi : Γ ⊢[PRAAx] lt i C) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst3 (byClass P r) i j (pairT h y) ≐
      inst3 (byClass P r) i (inst2 v j (pairT g y)) (pairT zero y) := by
  refine (class_at P r _ _ _ _).eqTrans (Prf.eqTrans ?_ (class_at P r _ _ _ _).eqSymm)
  ipra_rw [neutral_at _ _ _ _ a hi] using [subst_inst3]
  ipra_specialize e at i as t with [hi] using [addresses,subst_addressRow]
  ipra_elim t at j with [hj] using [addressRow,subst_inst3]

theorem on_columns (P : PTm 3) (r v w : PTm 2) (θ : PTm 1) (K C d h g y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (hk : Γ ⊢[PRAAx] le one K)
    (a : Γ ⊢[PRAAx] neutral r C y) (e : Γ ⊢[PRAAx] addresses P r v C d h g y)
    (u : Γ ⊢[PRAAx] inclusion v w d d (pairT g y)) :
    let S := packetProgram (byClass P r) θ
    let U := adjoint (select v d d (pairT g y)) d d
    Γ ⊢[PRAAx] same (translate S (K*C) d h y)
      (rightMap (translate S (K*C) d zero y) U (K*C) d d) (K*C) d := by
  dsimp only
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [key,hk,a,e,u] using [subst_block,subst_neutral,subst_inclusion,
    subst_addresses,subst_adjoint,subst_select,subst_translate,subst_rightMap,subst_cell]
  have t := (image _ _ _ _ _ _ u hj).andE₁
  have x := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hk) hi
  exact (transport _ _ _ _ _ _ _ _ _ _ _ _ key hi hi hj t
    (address_at _ _ _ _ _ _ _ _ _ _ a e x hj) (.eqRefl _)).eqTrans
      (right_at _ _ _ _ _ _ _ hi hj t).eqSymm

theorem covariance_of_addresses (P : PTm 3) (r index v w : PTm 2) (θ : PTm 1) (K C d g y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (hk : Γ ⊢[PRAAx] le one K)
    (a : Γ ⊢[PRAAx] neutral r C y)
    (e : Γ ⊢[PRAAx] addresses P r v C d (inst2 index g y) g y)
    (u : Γ ⊢[PRAAx] inclusion v w d d (pairT g y))
    (t : Γ ⊢[PRAAx] inclusion w v d d (pairT g y)) :
    Γ ⊢[PRAAx] covariance (packetProgram (byClass P r) θ) index (sourceOperator v)
      (K*C) d y (pairT d y) g := by
  dsimp only [covariance]
  ipra_rw [source_at v] using [subst_coisometry,subst_same,subst_rightMap]
  exact .andI (SpreadCoisometryComposition.coisometry_adjoint (isometry_of_inverse _ _ _ _ u t))
    (on_columns _ _ _ _ _ _ _ _ _ _ _ key hk a e u)

#print axioms source_at
#print axioms address_at
#print axioms on_columns
#print axioms covariance_of_addresses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
