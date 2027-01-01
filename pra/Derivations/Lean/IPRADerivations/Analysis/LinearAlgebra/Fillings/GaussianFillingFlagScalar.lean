import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchColumn
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagMinimal

/-! # A scalar action on the flag subspace

To test whether B acts by a on the range of the flag projection,
apply minimality to B + I − aI. For a matrix commuting with the
grouped action it suffices to test the single initial column. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical qadd qadd_canonical)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianReciprocalHorner (qsub_add_cancel)
open GaussianRationalMetric (qsub)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qadd_congr qsub_congr)
open SpreadCodedMatrixAlgebra (matId subst_matId matAdd subst_matAdd matAdd_at matSub subst_matSub
  matSub_at matScale subst_matScale matAdd_congr matSub_congr matScale_congr rightMap_add_left
  rightMap_sub_left rightMap_scale_left rightMap_scale_right rightMap_id_left same_refl
  canonicalCells subst_canonicalCells canonical_at canonical_of_same canonical_of_self_adjoint
  rightMap_canonical matScale_canonical)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row subst_same read chain flip pre post assoc)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y B a r k X : PTm n} {g : PTm 2}

def scalesOrbit (g : PTm 2) (B a D d y : PTm n) :=
  let r := retainedFillingCount (Syn.shift D) (Syn.shift d)
  let v := vector (Syn.shift D) (byGroup g (var 0) (Syn.shift d) (Syn.shift y)) (Syn.shift d)
  Fm.all (same (rightMap (Syn.shift B) v r r one) (matScale (Syn.shift a) v r one) r one)

ipra_subst scalesOrbit [Syn.subst_shift,Syn.shift_subst,subst_same,subst_rightMap,subst_matScale,
  subst_vector,subst_retainedFillingCount,subst_byGroup]

theorem scalesOrbit_at (W : PTm n) (e : Γ ⊢[PRAAx] scalesOrbit g B a D d y) :
    let r := retainedFillingCount D d
    let V := vector D (byGroup g W d y) d
    Γ ⊢[PRAAx] same (rightMap B V r r one) (matScale a V r one) r one := by
  dsimp only
  ipra_elim e at W using [scalesOrbit,subst_same,subst_rightMap,subst_matScale,subst_vector,
    subst_byGroup,subst_retainedFillingCount]

private def test (B a r : PTm n) := matSub (matAdd B (matId r) r r) (matScale a (matId r) r r) r r

ipra_subst test

private theorem cancel {x y z : PTm n} (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y) (h : Γ ⊢[PRAAx] qsub (qadd x z) y ≐ z) :
    Γ ⊢[PRAAx] x ≐ y := by
  have e := (add_sub_right y _ (qadd_canonical (Γ := Γ) x z)).eqSymm.eqTrans (qadd_congr (.eqRefl y) h)
  exact ipra_chain [← qsub_add_cancel x z hx,qsub_congr e (.eqRefl _),qsub_add_cancel y z hy]

private theorem test_fixed (B a : PTm n) (hc : Γ ⊢[PRAAx] canonicalCells X r k) :
    (Γ ⊢[PRAAx] same (rightMap (test B a r) X r r k) X r k) ↔
    (Γ ⊢[PRAAx] same (rightMap B X r r k) (matScale a X r k) r k) := by
  have id := rightMap_id_left X r k hc
  have e := chain (rightMap_sub_left _ _ X r r k)
    (matSub_congr (chain (rightMap_add_left B _ X r r k) (matAdd_congr (same_refl _ _ _) id))
      (chain (rightMap_scale_left a _ X r r k) (matScale_congr (.eqRefl _) id)))
  constructor
  · intro h
    have f := chain (flip e) h
    have left := rightMap_canonical (Γ := Γ) B X r r k
    have right := matScale_canonical (Γ := Γ) a X r k
    unfold same row
    ipra_enter [hi,hj] with [f,left,right] using [subst_same,subst_canonicalCells,
      subst_matSub,subst_matAdd,subst_matScale,subst_rightMap]
    ipra_scope [i,j] sh Δ shifting [X]
    refine cancel (z := cell X' i j) (canonical_at left hi hj) (canonical_at right hi hj) ?_
    exact ipra_chain [← qsub_congr (matAdd_at _ _ _ _ _ _ hi hj) (.eqRefl _),
      ← matSub_at _ _ _ _ _ _ hi hj, read f hi hj]
  · intro h
    refine chain e (chain (matSub_congr (matAdd_congr h (same_refl _ _ _)) (same_refl _ _ _)) ?_)
    unfold same row
    ipra_enter [hi,hj] with [hc] using [subst_canonicalCells,subst_matSub,subst_matAdd,subst_matScale]
    exact ipra_chain [matSub_at _ _ _ _ _ _ hi hj,qsub_congr (matAdd_at _ _ _ _ _ _ hi hj) (.eqRefl _),
      qadd_sub_cancel _ _ (canonical_at hc hi hj)]

private theorem test_fixes_orbit (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (e : Γ ⊢[PRAAx] scalesOrbit g B a D d y) :
    Γ ⊢[PRAAx] fixesOrbit g (test B a (retainedFillingCount D d)) D d y := by
  refine .allI ?_
  have hd' := hd.shift
  have c' := c.shift
  have h' := h.shift
  have e' := e.shift
  simp only [Fm.shift,Syn.shift,subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_test,subst_retainedFillingCount,subst_scalesOrbit] at hd' c' h' e' ⊢
  have fixed := orbit_fixed (var 0) hd' c' h'
  have hc := canonical_of_same (flip fixed) (rightMap_canonical _ _ _ _ _)
  exact (test_fixed _ _ hc).mpr (scalesOrbit_at (var 0) e')

theorem flag_scalar (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (e : Γ ⊢[PRAAx] scalesOrbit g B a D d y) :
    let r := retainedFillingCount D d
    let P := flagProjection (labelled g D E d M y) d
    Γ ⊢[PRAAx] same (rightMap B P r r r) (matScale a P r r) r r := by
  have hc := canonical_of_self_adjoint (flag_orthogonal (Γ := Γ) (labelled g D E d M y) d).andE₁
  ipra_rw [labelled_count g D E d M y] at hc using [subst_canonicalCells]
  exact (test_fixed B a hc).mp (flag_minimal hd c h (test_fixes_orbit hd c h e))

#print axioms subst_scalesOrbit
#print axioms scalesOrbit_at
#print axioms flag_scalar

def commutesGrouped (g : PTm 2) (B D d y : PTm n) :=
  let r := retainedFillingCount (Syn.shift D) (Syn.shift d)
  let U := operator (Syn.shift D) (byGroup g (var 0) (Syn.shift d) (Syn.shift y)) (Syn.shift d)
  Fm.all (same (rightMap (Syn.shift B) U r r r) (rightMap U (Syn.shift B) r r r) r r)

ipra_subst commutesGrouped [Syn.subst_shift,Syn.shift_subst,subst_same,subst_rightMap,subst_operator,
  subst_retainedFillingCount,subst_byGroup]

theorem commutesGrouped_at (W : PTm n) (e : Γ ⊢[PRAAx] commutesGrouped g B D d y) :
    let r := retainedFillingCount D d
    let U := operator D (byGroup g W d y) d
    Γ ⊢[PRAAx] same (rightMap B U r r r) (rightMap U B r r r) r r := by
  dsimp only
  ipra_elim e at W using [commutesGrouped,subst_same,subst_rightMap,subst_operator,subst_byGroup,
    subst_retainedFillingCount]

theorem seed_action (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    let r := retainedFillingCount D d
    Γ ⊢[PRAAx] same (rightMap (operator D W d) (seed D d) r r one) (vector D W d) r one := by
  dsimp only [seed]
  ipra_rw [← init] using [subst_same,subst_rightMap,subst_seedAt]
  unfold same row
  ipra_enter [hi,hj] with [hd] using [subst_fillingValid,subst_rightMap,subst_operator,subst_seedAt,
    subst_columns,subst_vector,subst_retainedFillingCount]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact (seedAt_action _ hd (columns_valid _ _ hd) hi).eqTrans (vector_at _ _ _ hi).eqSymm

private theorem transfer {U S V : PTm n}
    (orbit : Γ ⊢[PRAAx] same (rightMap U S r r one) V r one)
    (commute : Γ ⊢[PRAAx] same (rightMap B U r r r) (rightMap U B r r r) r r)
    (scalar : Γ ⊢[PRAAx] same (rightMap B S r r one) (matScale a S r one) r one) :
    Γ ⊢[PRAAx] same (rightMap B V r r one) (matScale a V r one) r one := by
  refine chain (pre B r (flip orbit)) (chain (flip (assoc B U S r r r one)) ?_)
  refine chain (post S one commute) (chain (assoc U B S r r r one) ?_)
  exact chain (pre U r scalar) (chain (rightMap_scale_right a U S r r one)
    (matScale_congr (.eqRefl _) orbit))

theorem scalesOrbit_of_seed (hd : Γ ⊢[PRAAx] fillingValid D d)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (commute : Γ ⊢[PRAAx] commutesGrouped g B D d y)
    (scalar : let r := retainedFillingCount D d
              Γ ⊢[PRAAx] same (rightMap B (seed D d) r r one) (matScale a (seed D d) r one) r one) :
    Γ ⊢[PRAAx] scalesOrbit g B a D d y := by
  refine .allI ?_
  have hd' := hd.shift
  have init' := init.shift
  have comm' := commute.shift
  have scalar' := scalar.shift
  simp only [Fm.shift,Syn.shift,Fm.subst_eq,subst_fillingValid,subst_columns,subst_initialFilling,
    subst_commutesGrouped,subst_same,subst_rightMap,subst_matScale,subst_seed,
    subst_retainedFillingCount,one,PTm.subst_succ,PTm.subst_zero] at hd' init' comm' scalar' ⊢
  exact transfer (seed_action _ hd' init') (commutesGrouped_at (var 0) comm') scalar'

theorem flag_scalar_of_seed (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (commute : Γ ⊢[PRAAx] commutesGrouped g B D d y)
    (scalar : let r := retainedFillingCount D d
              Γ ⊢[PRAAx] same (rightMap B (seed D d) r r one) (matScale a (seed D d) r one) r one) :
    let r := retainedFillingCount D d
    let P := flagProjection (labelled g D E d M y) d
    Γ ⊢[PRAAx] same (rightMap B P r r r) (matScale a P r r) r r :=
  flag_scalar hd c h (scalesOrbit_of_seed hd init commute scalar)

#print axioms subst_commutesGrouped
#print axioms commutesGrouped_at
#print axioms seed_action
#print axioms scalesOrbit_of_seed
#print axioms flag_scalar_of_seed

end LeanProofs.IPRA.Analysis.GaussianFillingAction
