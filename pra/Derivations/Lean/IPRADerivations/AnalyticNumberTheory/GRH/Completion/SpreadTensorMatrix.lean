import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGaussianFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTensorInjective
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound

/-! The real signed difference matrix as an actual Gaussian-rational
table. Its coefficient vectors are cleared separately into real and
imaginary signed integer lists with one common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTensorMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_length table_lookup table_row_length subst_table)
open GaussianRationalRowElimination (shape dotBody dotData dot_body_at)
open GaussianRationalHorner (represents represents_congr)
open GaussianRootAlgebra (equal_refl)
open GaussianRationalSyntheticDivision (qmul_congr)
open ComplexLogarithmRemainder (re im code)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open SpreadRamifiedArray (unpack unpack_at pack)
open SpreadRamifiedTensor (basis subst_basis combination combination_at data)
open SpreadGaussianScale (denominator numerator subst_numerator positive value)
open SpreadGaussianFold (scalar product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 3 :=
  let t := var 2
  scalar (basis (fstT t) (fstT (sndT t)) (sndT (sndT t)) (var 0) (var 1))

def matrix (c z f : PTm n) :=
  table body (c*pw (succ z) f) (c*pw z f) (pairT c (pairT z f))

ipra_subst matrix

theorem shape_matrix (c z f : PTm n) :
    Γ ⊢[PRAAx] shape (matrix c z f) (c*pw (succ z) f) (c*pw z f) := by
  unfold matrix
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hi] using [subst_table]
  exact table_row_length _ _ _ _ _ hi

theorem entry (c z f i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f))
    (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] cell (matrix c z f) i j ≐ scalar (basis c z f i j) := by
  refine (table_lookup body _ _ (pairT c (pairT z f)) i j hi hj).eqTrans ?_
  ipra_eval [body,scalar,subst_basis]

def part (imag : Bool) (q : PTm n) := if imag then im q else re q

@[simp] theorem subst_part {m : ℕ} (σ : Fin n → PTm m) (imag : Bool) (q : PTm n) :
    ZT.subst σ (part imag q) = part imag (Syn.subst σ q) := by
  cases imag <;> simp [part]

private def coefficient (imag : Bool) : ZB :=
  let a := part imag (numerator (fstT (var 1 : PTm 2)) (sndT (var 1)) (var 0))
  ⟨a.pos,a.neg⟩

def signed (imag : Bool) (N x : PTm n) :=
  sequence (pack (coefficient imag)) N (pairT N x)

ipra_subst signed

theorem signed_at (imag : Bool) (N x j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    ZT.toZ Γ (unpack.val j (signed imag N x)) = ZT.toZ Γ (part imag (numerator N x j)) := by
  have eq := unpack_at (coefficient imag) j j (signed imag N x) (pairT N x) (sequence_decode _ hj)
  refine eq.trans (ZT.toZ_eq ?_)
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![j,pairT N x]
    (part imag (numerator (fstT (var 1 : PTm 2)) (sndT (var 1)) (var 0)))) _
  simp only [subst_part,subst_numerator,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair N x,snd_pair N x] using [subst_part,subst_numerator]
  exact ZT.derive rfl

theorem term (c z f i x j : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f))
    (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    let N := c*pw z f
    Γ ⊢[PRAAx] represents (inst2 dotBody j (dotData (matrix c z f) x i))
      (code (combination.val j (data c z f i (signed false N x)))
        (combination.val j (data c z f i (signed true N x)))) (denominator N x) := by
  intro N
  have eq := (dot_body_at (Γ := Γ) (matrix c z f) x i j).eqTrans
    (qmul_congr (entry _ _ _ _ _ hi hj) (.eqRefl _))
  refine represents_congr eq.eqSymm (equal_refl _) (.eqRefl _)
    (product _ _ _ _ _ _ (positive _ _) (value N x j hj) ?_ ?_)
  · rw [combination_at,ZT.toZ_mul,signed_at false N x j hj]
    rfl
  · rw [combination_at,ZT.toZ_mul,signed_at true N x j hj]
    rfl

theorem dot_zero (imag : Bool) (c z f x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f))
    (h : Γ ⊢[PRAAx] GaussianRationalRowElimination.rowDot (matrix c z f) (c*pw z f) x i ≐
      GaussianRationalHorner.qzero) :
    ZT.toZ Γ (combination.sum (c*pw z f) (data c z f i (signed imag (c*pw z f) x))) = 0 := by
  let N := c*pw z f
  let e := fun imag => ZT.toZ Γ (combination.sum N (data c z f i (signed imag N x))) = 0
  suffices e false ∧ e true from by
    cases imag
    · exact this.1
    · exact this.2
  refine SpreadGaussianFold.zero_sums dotBody combination combination N
    (data c z f i (signed false N x)) (data c z f i (signed true N x))
    (dotData (matrix c z f) x i) _ (positive N x) ?_ h
  ipra_enter [hj] with [hi] using [N,SpreadRamifiedTensor.subst_data,subst_matrix,subst_signed,
    GaussianRationalRowElimination.subst_dotData,SpreadGaussianScale.subst_denominator]
  exact term (Syn.shift c) (Syn.shift z) (Syn.shift f) (Syn.shift i) (Syn.shift x) (var 0) hi hj

#print axioms dot_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTensorMatrix
