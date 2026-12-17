import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaAddresses

/-! # Assemble the selected packet addresses from one support matrix

Use the first packet of each class as the action and projection
template. Replace its support by each column of the supplied matrix.
The auxiliary part of the original table is copied verbatim. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 9700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (flag long short)
open RationalArithmetic (select select_one select_zero)
open RationalBlockMatrices (subMat subMat_at)
open TerminalLatticeSample (table_ext sameCells sameList)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P U X c k r i j t : PTm n}

def withSupport (A U X j : PTm n) :=
  pairT (fstT A) (pairT (subMat U zero j X one) (group A))

def assembleBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  select (flag (sndT b) (var 1)) (cell (fstT a) (var 0) (var 1))
    (withSupport (cell (fstT a) (var 0) zero) (sndT a) (fstT b) (var 1))

def assemble (P U c k X r : PTm n) :=
  table assembleBody c k (pairT (pairT P U) (pairT X r))

ipra_subst withSupport
ipra_subst assemble

theorem assemble_at (P U X r : PTm n) (ht : Γ ⊢[PRAAx] lt t c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (assemble P U c k X r) t j ≐
      select (flag r j) (cell P t j) (withSupport (cell P t zero) U X j) := by
  refine (table_lookup assembleBody c k (pairT (pairT P U) (pairT X r)) t j ht hj).eqTrans ?_
  ipra_eval [assembleBody]

theorem assemble_selected (P U X : PTm n) (ht : Γ ⊢[PRAAx] lt t c)
    (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (assemble P U c k X r) t j ≐ withSupport (cell P t zero) U X j :=
  (assemble_at _ _ _ _ ht (lt_of_lt_of_le hj hr)).eqTrans (select_one _ _ _ (short _ _ hj))

theorem assemble_auxiliary (P U X : PTm n) (ht : Γ ⊢[PRAAx] lt t c)
    (hj : Γ ⊢[PRAAx] lt j k) (low : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (assemble P U c k X r) t j ≐ cell P t j :=
  (assemble_at _ _ _ _ ht hj).eqTrans (select_zero _ _ _ (long _ _ low))

theorem template_parts (A U X j : PTm n) :
    Γ ⊢[PRAAx] fstT (withSupport A U X j) ≐ fstT A ⋏
      group (withSupport A U X j) ≐ group A ⋏ support (withSupport A U X j) ≐ subMat U zero j X one := by
  have h := snd_pair (Γ := Γ) (fstT A) (pairT (subMat U zero j X one) (group A))
  exact .andI (fst_pair _ _) (.andI h.sndE h.fstE)

theorem selected_parts (P U X : PTm n) (ht : Γ ⊢[PRAAx] lt t c)
    (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    let A := cell (assemble P U c k X r) t j
    Γ ⊢[PRAAx] fstT A ≐ fstT (cell P t zero) ⋏ group A ≐ group (cell P t zero) ⋏
      support A ≐ subMat U zero j X one := by
  dsimp only
  ipra_rw [assemble_selected P U X ht hr hj] using [subst_group,subst_support]
  exact template_parts _ _ _ _

theorem assemble_shared (P U X : PTm n) (ht : Γ ⊢[PRAAx] lt t c)
    (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] shared (assemble P U c k X r) t r := by
  unfold shared
  ipra_enter [hj] with [ht,hr] using [subst_cell,subst_group,subst_assemble]
  ipra_scope j sh Δ shifting [P,U,X,r]
  have e := selected_parts P' U' X' ht hr hj
  have f := selected_parts P' U' X' ht hr (lt_of_le_of_lt (zero_le _) hj)
  exact .andI (e.andE₁.eqTrans f.andE₁.eqSymm) (e.andE₂.andE₁.eqTrans f.andE₂.andE₁.eqSymm)

theorem assemble_entry (P U : PTm n) (ht : Γ ⊢[PRAAx] lt t c)
    (hr : Γ ⊢[PRAAx] le r k) (hi : Γ ⊢[PRAAx] lt i X) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (supports (assemble P U c k X r) t X r) i j ≐ cell U i j := by
  have e := (selected_parts P U X ht hr hj).andE₂.andE₂
  exact (supports_at _ _ hi hj).eqTrans ((cell_congr e (.eqRefl _) (.eqRefl _)).eqTrans
    ((subMat_at U zero j X one i zero hi (le_refl one)).eqTrans (cell_congr (.eqRefl _)
      (zero_add _) (add_zero _))))

theorem assemble_supports (f : PTm 3) (P V X : PTm n)
    (ht : Γ ⊢[PRAAx] lt t c) (hr : Γ ⊢[PRAAx] le r k) :
    let U := table f X r V
    Γ ⊢[PRAAx] supports (assemble P U c k X r) t X r ≐ U := by
  refine table_ext _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] with [ht,hr] using [subst_supports,subst_assemble,
    GaussianRationalFiberVandermonde.subst_table]
  exact assemble_entry _ _ ht hr hi hj

#print axioms assemble_auxiliary
#print axioms assemble_shared
#print axioms assemble_supports

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial
