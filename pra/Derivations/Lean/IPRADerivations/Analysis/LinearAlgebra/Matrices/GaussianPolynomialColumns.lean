import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumnSpan
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianPolynomialCancellation
import IPRADerivations.Core.OffsetOrder

/-! # Testing matrix products away from polynomial roots

A power curve can meet singular matrices. An identity on the parameters
where an auxiliary polynomial is nonzero extends to the whole curve,
provided that polynomial has at least one nonzero coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialCancellation (agree evaluate_eq)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (qzero canonical evaluate subst_qzero subst_canonical subst_evaluate)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_dot_zero)
open GaussianRationalPolynomialDegree (nonzeroCoefficients subst_nonzeroCoefficients)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open RationalMatrixGrid (row_evaluation)
open SourceCoefficientReductionSemiRowBuffer (rowBuffer subst_rowBuffer row_buffer_length)
open SpreadMatrixTrace (same row subst_same read assoc chain flip pre)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X Y P J B m k W N i z : PTm n}

def sameOffRoots (G X Y m W : PTm n) :=
  Fm.all (canonical (var 0) ⟶ neg (evaluate (Syn.shift G) (var 0) ≐ qzero) ⟶
    same (rightMap (Syn.shift X) (powerColumn (var 0) (Syn.shift W))
        (Syn.shift m) (Syn.shift W) one)
      (rightMap (Syn.shift Y) (powerColumn (var 0) (Syn.shift W))
        (Syn.shift m) (Syn.shift W) one) (Syn.shift m) one)

ipra_subst sameOffRoots [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_evaluate,
  subst_qzero,subst_same,subst_rightMap,subst_powerColumn]

theorem sameOffRoots_at (h : Γ ⊢[PRAAx] sameOffRoots G X Y m W)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] neg (evaluate G z ≐ qzero)) :
    Γ ⊢[PRAAx] same (rightMap X (powerColumn z W) m W one)
      (rightMap Y (powerColumn z W) m W one) m one := by
  ipra_elim h at z with [hc,hz] using [sameOffRoots,subst_canonical,subst_evaluate,subst_qzero,
    subst_same,subst_rightMap,subst_powerColumn]

theorem sameOffRoots_row (h : Γ ⊢[PRAAx] sameOffRoots G X Y m (succ N))
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] agree G (rowBuffer X i N) (rowBuffer Y i N) := by
  ipra_enter [hc,hz] with [h,hi] using [agree,subst_sameOffRoots,subst_rowBuffer,
    subst_evaluate,subst_canonical,subst_qzero]
  have e := read (sameOffRoots_at h hc hz) hi (le_refl one)
  exact ipra_chain [← row_evaluation _ _ _ _,← right_map_cell _ _ _ _ _ _ _ hi (le_refl one),
    e,right_map_cell _ _ _ _ _ _ _ hi (le_refl one),row_evaluation _ _ _ _]

theorem sameOffRoots_dot (z : PTm n) (len : Γ ⊢[PRAAx] length G ≐ succ H)
    (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (h : Γ ⊢[PRAAx] sameOffRoots G X Y m W) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] scalarDot X (powerColumn z W) W i zero ≐
      scalarDot Y (powerColumn z W) W i zero := by
  ipra_cases zero_or_succ W as [empty,pos] with [len,nz,h,hi]
  · ipra_rw [empty] using [subst_scalarDot,subst_powerColumn]
    exact (scalar_dot_zero _ _ _ _).eqTrans (scalar_dot_zero _ _ _ _).eqSymm
  · ipra_rw [pos] at h using [subst_sameOffRoots]
    ipra_rw [pos] using [subst_scalarDot,subst_powerColumn]
    have e := evaluate_eq z len nz (row_buffer_length _ _ _) (row_buffer_length _ _ _)
      (sameOffRoots_row h hi)
    exact ipra_chain [row_evaluation _ _ _ _,e,← row_evaluation _ _ _ _]

theorem sameOffRoots_powers (len : Γ ⊢[PRAAx] length G ≐ succ H)
    (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (h : Γ ⊢[PRAAx] sameOffRoots G X Y m W) :
    Γ ⊢[PRAAx] samePowers X Y m W := by
  unfold samePowers same row
  ipra_enter [hi,hj] with [len,nz,h] using [subst_length,subst_nonzeroCoefficients,subst_sameOffRoots,
    subst_cell,subst_rightMap,subst_powerColumn]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact ipra_chain [right_map_cell _ _ _ _ _ _ _ hi (le_refl one),
    sameOffRoots_dot _ len nz h hi,← right_map_cell _ _ _ _ _ _ _ hi (le_refl one)]

/-- P fixes J applied to the sample of B at every canonical parameter off the roots of G. -/
def fixesOffRoots (G P J B m k W : PTm n) :=
  let V := rightMap (Syn.shift J)
    (rightMap (Syn.shift B) (powerColumn (var 0) (Syn.shift W)) (Syn.shift k) (Syn.shift W) one)
    (Syn.shift m) (Syn.shift k) one
  Fm.all (canonical (var 0) ⟶ neg (evaluate (Syn.shift G) (var 0) ≐ qzero) ⟶
    same (rightMap (Syn.shift P) V (Syn.shift m) (Syn.shift m) one) V (Syn.shift m) one)

ipra_subst fixesOffRoots [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_evaluate,
  subst_qzero,subst_same,subst_rightMap,subst_powerColumn]

theorem fixesOffRoots_at (h : Γ ⊢[PRAAx] fixesOffRoots G P J B m k W)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] neg (evaluate G z ≐ qzero)) :
    let V := rightMap J (rightMap B (powerColumn z W) k W one) m k one
    Γ ⊢[PRAAx] same (rightMap P V m m one) V m one := by
  dsimp only
  ipra_elim h at z with [hc,hz] using [fixesOffRoots,subst_canonical,subst_evaluate,subst_qzero,
    subst_same,subst_rightMap,subst_powerColumn]

theorem fixesOffRoots_product (len : Γ ⊢[PRAAx] length G ≐ succ H)
    (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (h : Γ ⊢[PRAAx] fixesOffRoots G P J B m k W) :
    Γ ⊢[PRAAx] same (rightMap P (rightMap J B m k W) m m W) (rightMap J B m k W) m W := by
  refine same_products (sameOffRoots_powers len nz ?_)
  ipra_enter [hc,hz] with [h] using [sameOffRoots,subst_fixesOffRoots,subst_rightMap,
    subst_powerColumn,subst_canonical,subst_evaluate,subst_qzero,subst_same]
  ipra_scope z sh Δ shifting [P,J,B,m,k,W]
  have e := assoc (Γ := Δ) J' B' (powerColumn z W') m' k' W' one
  exact ipra_chain chain [assoc _ _ _ _ _ _ _,pre P' m' e,fixesOffRoots_at h hc hz,flip e]

#print axioms subst_sameOffRoots
#print axioms sameOffRoots_at
#print axioms sameOffRoots_row
#print axioms sameOffRoots_dot
#print axioms sameOffRoots_powers
#print axioms subst_fixesOffRoots
#print axioms fixesOffRoots_at
#print axioms fixesOffRoots_product

end LeanProofs.IPRA.Analysis.GaussianPowerColumn
