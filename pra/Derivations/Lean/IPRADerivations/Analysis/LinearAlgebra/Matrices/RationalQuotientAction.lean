import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalMatrix

/-! # Compressing transition and diagonal matrices onto a finite quotient

Given a class map `q : m → d` with a section `a : d → m` (`q (a i) = i`),
restricting any operator `U` via `(rows q, rows a)` reads row `a i` of
`U * rows q`. For deterministic transition matrices `rows f` descending to
`rows g` and for diagonal marks pulled back along `q`, the compression
evaluates directly to `rows g` and the coarse diagonal matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds embeds_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDiagonalMatrix (diagonal subst_diagonal diagonal_diag diagonal_off)
open RationalDivision (multiply_zero_left multiply_one_right rationalEq_of_eq rationalEq_refl
  rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarZero)
open RationalInvariantSubspace (restrict subst_restrict)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a f g : PTm 2}
  {m d w u z U S₁ S₂ i j r : PTm n}

def quotientMaps (q f g : PTm 2) (m d w u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (inst2 q (var 0) (Syn.shift w)) (Syn.shift d) ⋏
    lt (inst2 f (var 0) (Syn.shift u)) (Syn.shift m) ⋏
    (inst2 q (inst2 f (var 0) (Syn.shift u)) (Syn.shift w) ≐
      inst2 g (inst2 q (var 0) (Syn.shift w)) (Syn.shift z)))

def sectionMaps (q a f g : PTm 2) (m d w u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    lt (inst2 f (inst2 a (var 0) (Syn.shift w)) (Syn.shift u)) (Syn.shift m) ⋏
    lt (inst2 g (var 0) (Syn.shift z)) (Syn.shift d) ⋏
    (inst2 q (inst2 f (inst2 a (var 0) (Syn.shift w)) (Syn.shift u)) (Syn.shift w) ≐
      inst2 g (var 0) (Syn.shift z)))

def classBounded (q : PTm 2) (m d w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ lt (inst2 q (var 0) (Syn.shift w)) (Syn.shift d))

def diagonalPullback (q : PTm 2) (S₁ S₂ m w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalEq (entry (Syn.shift S₁) (var 0))
      (entry (Syn.shift S₂) (inst2 q (var 0) (Syn.shift w))))

ipra_subst quotientMaps [Syn.subst_shift,Syn.shift_subst,subst_inst2]
ipra_subst sectionMaps [Syn.subst_shift,Syn.shift_subst,subst_inst2]
ipra_subst classBounded [Syn.subst_shift,Syn.shift_subst,subst_inst2]
ipra_subst diagonalPullback [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_entry,subst_inst2]

theorem quotientMaps_at (h : Γ ⊢[PRAAx] quotientMaps q f g m d w u z) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] lt (inst2 q r w) d ⋏ lt (inst2 f r u) m ⋏
      (inst2 q (inst2 f r u) w ≐ inst2 g (inst2 q r w) z) := by
  ipra_elim h at r with [hr] using [quotientMaps,subst_inst2]

theorem sectionMaps_at (h : Γ ⊢[PRAAx] sectionMaps q a f g m d w u z) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] lt (inst2 f (inst2 a i w) u) m ⋏ lt (inst2 g i z) d ⋏
      (inst2 q (inst2 f (inst2 a i w) u) w ≐ inst2 g i z) := by
  ipra_elim h at i with [hi] using [sectionMaps,subst_inst2]

theorem classBounded_at (h : Γ ⊢[PRAAx] classBounded q m d w) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] lt (inst2 q r w) d := by
  ipra_elim h at r with [hr] using [classBounded,subst_inst2]

theorem diagonalPullback_at (h : Γ ⊢[PRAAx] diagonalPullback q S₁ S₂ m w) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] rationalEq (entry S₁ r) (entry S₂ (inst2 q r w)) := by
  ipra_elim h at r with [hr] using [diagonalPullback,subst_rationalEq,subst_entry,subst_inst2]

theorem quotient_restrict_at (U : PTm n) (sec : Γ ⊢[PRAAx] embeds a q d m w)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq
      (cell (restrict (rows q m d w) (rows a d m w) U m d) i j)
      (cell (matMul U (rows q m d w) m m d) (inst2 a i w) j) :=
  select_left (matMul U (rows q m d w) m m d) sec hi hj

theorem rows_quotient_intertwine (hqm : Γ ⊢[PRAAx] quotientMaps q f g m d w u z) :
    Γ ⊢[PRAAx] matEq (matMul (rows f m m u) (rows q m d w) m m d)
      (matMul (rows q m d w) (rows g d d z) m d d) m d := by
  unfold matEq matEqRow
  ipra_enter [hr,hj] with [hqm] using [subst_quotientMaps,subst_rows,subst_matMul,
    subst_rationalEq,subst_cell]
  ipra_scope [r,j] sh Δ shifting [w,u,z,m,d]
  have step := quotientMaps_at hqm hr
  have fq := (quotientMaps_at hqm step.andE₂.andE₁).andE₁
  have gq := lt_congr step.andE₂.andE₂ (.eqRefl _) fq
  have lhs := rationalEq_trans (pullback_at (rows q m' d' w') hr hj step.andE₂.andE₁)
    (rationalEq_of_eq (rows_indicator q step.andE₂.andE₁ hj fq))
  have rhs := rationalEq_trans (pullback_at (rows g d' d' z') hr hj step.andE₁)
    (rationalEq_of_eq (rows_indicator g step.andE₁ hj gq))
  exact rationalEq_trans lhs
    (rationalEq_trans (rationalEq_of_eq (natCode_congr (Common.congrEqb step.andE₂.andE₂ (.eqRefl _))))
      (rationalEq_symm rhs))

theorem restrict_rows_quotient (sec : Γ ⊢[PRAAx] embeds a q d m w)
    (hqm : Γ ⊢[PRAAx] quotientMaps q f g m d w u z) :
    Γ ⊢[PRAAx] matEq (restrict (rows q m d w) (rows a d m w) (rows f m m u) m d)
      (rows g d d z) d d := by
  unfold restrict
  exact ipra_chain matEq_trans [
    matMul_congr_right (rows a d m w) d m d (rows_quotient_intertwine hqm),
    matEq_symm (matMul_assoc (rows a d m w) (rows q m d w) (rows g d d z) d m d d),
    matMul_congr_left (rows g d d z) d d d (rows_section sec),
    matMul_id_left (rows g d d z) d d]

theorem restrict_rows_at_section (sec : Γ ⊢[PRAAx] embeds a q d m w)
    (hsm : Γ ⊢[PRAAx] sectionMaps q a f g m d w u z) :
    Γ ⊢[PRAAx] matEq (restrict (rows q m d w) (rows a d m w) (rows f m m u) m d)
      (rows g d d z) d d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [sec,hsm] using [subst_embeds,subst_sectionMaps,subst_restrict,
    subst_rows,subst_matMul,subst_rationalEq,subst_cell]
  ipra_scope [i,j] sh Δ shifting [w,u,z,m,d]
  have e := embeds_at sec hi
  have step := sectionMaps_at hsm hi
  have qf := lt_congr step.andE₂.andE₂.eqSymm (.eqRefl _) step.andE₂.andE₁
  have lhs := rationalEq_trans (quotient_restrict_at (rows f m' m' u') sec hi hj)
    (rationalEq_trans (pullback_at (rows q m' d' w') e.andE₁ hj step.andE₁)
      (rationalEq_of_eq (rows_indicator q step.andE₁ hj qf)))
  have rhs := rationalEq_of_eq (rows_indicator g hi hj step.andE₂.andE₁)
  exact rationalEq_trans lhs
    (rationalEq_trans (rationalEq_of_eq (natCode_congr (Common.congrEqb step.andE₂.andE₂ (.eqRefl _))))
      (rationalEq_symm rhs))

theorem diagonal_mul_at (S B : PTm n) {K : PTm n}
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (diagonal S m) B m m K) r j)
      (RationalArithmetic.multiply (entry S r) (cell B r j)) := by
  have single := matMul_cell_single (A := diagonal S m) (B := B) (M := m) (N := m) (K := K)
    hr hj hr (by
      ipra_enter [hl,hne] with [hr] using [subst_diagonal,subst_cell]
      exact (RationalAlgebra.multiply_congr (diagonal_off _ _ _ _ hr hl (by
          ipra_enter [eq] with [hne]
          exact hne.impE eq.eqSymm)) (.eqRefl _)).eqTrans (multiply_zero_left _))
  exact rationalEq_of_eq (single.eqTrans
    (RationalAlgebra.multiply_congr (diagonal_diag S m r r hr hr (.eqRefl r)) (.eqRefl _)))

theorem diagonal_pullback_intertwine
    (hb : Γ ⊢[PRAAx] classBounded q m d w)
    (hd : Γ ⊢[PRAAx] diagonalPullback q S₁ S₂ m w) :
    Γ ⊢[PRAAx] matEq (matMul (diagonal S₁ m) (rows q m d w) m m d)
      (matMul (rows q m d w) (diagonal S₂ d) m d d) m d := by
  unfold matEq matEqRow
  ipra_enter [hr,hj] with [hb,hd] using [subst_classBounded,subst_diagonalPullback,subst_diagonal,
    subst_rows,subst_matMul,subst_rationalEq,subst_cell]
  ipra_scope [r,j] sh Δ shifting [w,m,d,S₁,S₂]
  have qr := classBounded_at hb hr
  have lhs := rationalEq_trans (diagonal_mul_at S₁' (rows q m' d' w') hr hj)
    (rationalEq_of_eq (RationalAlgebra.multiply_congr (.eqRefl _) (rows_indicator q hr hj qr)))
  have rhs := pullback_at (diagonal S₂' d') hr hj qr
  ipra_cases eq_or_ne (inst2 q r w') j as [eqj,nej] with [hr,hj,qr,hd,lhs,rhs]
  · ipra_rw [eqb_of_eq eqj] at lhs using [subst_natCode]
    have lhs' := rationalEq_trans lhs
      (rationalEq_of_eq (RationalDivision.multiply_one_right _))
    have lhs'' := rationalEq_trans lhs'
      (RationalDivision.rationalEq_recode _)
    have rhs' := rationalEq_trans rhs
      (rationalEq_of_eq (diagonal_diag S₂' _ _ j qr hj eqj))
    exact rationalEq_trans lhs'' (rationalEq_trans (diagonalPullback_at hd hr) (rationalEq_symm rhs'))
  · ipra_rw [eqb_of_ne nej] at lhs using [subst_natCode]
    have lhs' := rationalEq_trans lhs
      (rationalEq_of_eq (RationalDivision.multiply_zero_right _))
    have rhs' := rationalEq_trans rhs
      (rationalEq_of_eq (diagonal_off S₂' _ _ j qr hj nej))
    exact rationalEq_trans lhs' (rationalEq_symm rhs')

theorem restrict_diagonal_pullback
    (sec : Γ ⊢[PRAAx] embeds a q d m w)
    (hb : Γ ⊢[PRAAx] classBounded q m d w)
    (hd : Γ ⊢[PRAAx] diagonalPullback q S₁ S₂ m w) :
    Γ ⊢[PRAAx] matEq (restrict (rows q m d w) (rows a d m w) (diagonal S₁ m) m d)
      (diagonal S₂ d) d d := by
  unfold restrict
  exact ipra_chain matEq_trans [
    matMul_congr_right (rows a d m w) d m d (diagonal_pullback_intertwine hb hd),
    matEq_symm (matMul_assoc (rows a d m w) (rows q m d w) (diagonal S₂ d) d m d d),
    matMul_congr_left (diagonal S₂ d) d d d (rows_section sec),
    matMul_id_left (diagonal S₂ d) d d]

#print axioms quotientMaps_at
#print axioms sectionMaps_at
#print axioms classBounded_at
#print axioms diagonalPullback_at
#print axioms quotient_restrict_at
#print axioms rows_quotient_intertwine
#print axioms restrict_rows_quotient
#print axioms restrict_rows_at_section
#print axioms diagonal_mul_at
#print axioms diagonal_pullback_intertwine
#print axioms restrict_diagonal_pullback

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
