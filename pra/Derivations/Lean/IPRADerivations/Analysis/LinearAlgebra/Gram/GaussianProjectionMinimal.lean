import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionOnto
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumnSpan

/-! # The smallest projection fixing a polynomial family

An operator fixing every evaluation fixes every combination of
coefficient columns. Interpolation recovers canonical values and
multiplication ignores the choice of representatives. In particular
the inputs need no canonicality or independence hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadMatrixTrace (same row subst_same assoc chain flip pre post reverse_product star)
open SpreadNeighborTraceReduction (presented preserves)
open SpreadProjectionPairing (orthogonal of_onto)
open SpreadProjectorSize (onto subst_onto)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q B C m W N : PTm n}

theorem same_combinations (X k : PTm n) (h : Γ ⊢[PRAAx] samePowers B C m W) :
    Γ ⊢[PRAAx] same (rightMap B X m W k) (rightMap C X m W k) m k := by
  unfold same row
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rightMap,subst_samePowers]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hi,h] using [subst_samePowers,subst_scalarData]
  exact ipra_chain [scalar_body_at _ _ _ _ _, ← qmul_recode_left _ _,
    qmul_congr (recode_at h hi ht) (.eqRefl _), qmul_recode_left _ _, ← scalar_body_at _ _ _ _ _]

def fixesColumns (P B m W : PTm n) :=
  let v := rightMap (Syn.shift B) (powerColumn (var 0) (Syn.shift W))
    (Syn.shift m) (Syn.shift W) one
  Fm.all (same (rightMap (Syn.shift P) v (Syn.shift m) (Syn.shift m) one) v (Syn.shift m) one)

ipra_subst fixesColumns [Syn.subst_shift,Syn.shift_subst,subst_same,subst_rightMap,subst_powerColumn]

theorem fixesColumns_at (z : PTm n) (h : Γ ⊢[PRAAx] fixesColumns P B m W) :
    let v := rightMap B (powerColumn z W) m W one
    Γ ⊢[PRAAx] same (rightMap P v m m one) v m one := by
  dsimp only
  ipra_elim h at z using [fixesColumns,subst_same,subst_rightMap,subst_powerColumn]

theorem fixes_combinations (X k : PTm n) (h : Γ ⊢[PRAAx] fixesColumns P B m W) :
    Γ ⊢[PRAAx] same (rightMap P (rightMap B X m W k) m m k) (rightMap B X m W k) m k := by
  refine chain (flip (assoc P B X m m W k)) (same_combinations X k ?_)
  refine .allI ?_
  have hs := h.shift
  simp only [Fm.shift,Syn.shift,subst_fixesColumns,subst_rightMap] at hs ⊢
  exact chain (assoc _ _ _ _ _ _ _) (fixesColumns_at (var 0) hs)

theorem absorbs_onto (h : Γ ⊢[PRAAx] fixesColumns P B m W) :
    Γ ⊢[PRAAx] same (rightMap P (onto B m W) m m m) (onto B m W) m m := by
  have e := presented (Γ := Γ) B m W
  exact chain (pre P m e) (chain (fixes_combinations _ _ h) (flip e))

theorem onto_fixes (hb : Γ ⊢[PRAAx] shape B m W) :
    Γ ⊢[PRAAx] fixesColumns (onto B m W) B m W := by
  refine .allI ?_
  have hs := hb.shift
  simp only [Fm.shift,Syn.shift,subst_shape,subst_onto] at hs ⊢
  exact preserves _ _ hs

theorem orthogonal_unique (hp : Γ ⊢[PRAAx] orthogonal P m) (hq : Γ ⊢[PRAAx] orthogonal Q m)
    (hpq : Γ ⊢[PRAAx] same (rightMap P Q m m m) Q m m)
    (hqp : Γ ⊢[PRAAx] same (rightMap Q P m m m) P m m) :
    Γ ⊢[PRAAx] same P Q m m := by
  have e := chain (reverse_product P Q m m m)
    (chain (post _ _ hq.andE₁) (pre Q m hp.andE₁))
  exact chain (flip hqp) (chain (flip e) (chain (star hpq) hq.andE₁))

theorem same_onto (hb : Γ ⊢[PRAAx] shape B m W) (hc : Γ ⊢[PRAAx] shape C m N)
    (hbc : Γ ⊢[PRAAx] fixesColumns (onto B m W) C m N)
    (hcb : Γ ⊢[PRAAx] fixesColumns (onto C m N) B m W) :
    Γ ⊢[PRAAx] same (onto B m W) (onto C m N) m m :=
  orthogonal_unique (of_onto _ _ _ hb) (of_onto _ _ _ hc) (absorbs_onto hbc) (absorbs_onto hcb)

#print axioms same_combinations
#print axioms subst_fixesColumns
#print axioms fixesColumns_at
#print axioms fixes_combinations
#print axioms absorbs_onto
#print axioms onto_fixes
#print axioms orthogonal_unique
#print axioms same_onto

end LeanProofs.IPRA.Analysis.GaussianPowerColumn
