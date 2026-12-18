import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianWeightedTriangle
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionNorm

/-! The actual projected row satisfies Cauchy's inequality with
weights computed from the two absolute rational coordinates of
each coefficient. The number of columns is an arithmetic input. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (sign sign_congr sign_multiply sign_add)
open GaussianRationalFubini (row rowBody row_succ row_zero row_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalInvertibleNorm (norm_nonnegative)
open GaussianRationalL1 (qL1 qL1_nonnegative normSq_le_qL1_square)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply natCode_congr)
open GaussianRationalLinearProduct (scalar_zero_code)
open RationalAlgebra (multiply_monotone_right multiply_associative multiply_commutative
  multiply_congr add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalArithmetic (multiply)
open TerminalGoodProjectionNorm (groupEntry)
open private group_entry_at from IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionNorm
open private squared_norm_zero from IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "rsum" => RationalFiniteSum.sum

def massBody : PTm 2 := qL1 (cell (var 1) (var 0) zero)

def cost : PTm 3 := multiply (qL1 (cell (sndT (var 2)) (var 1) zero))
  (qnormSq (cell (fstT (var 2)) (var 0) (var 1)))

def mass (C k : PTm n) := rsum massBody k C
def energy (A C i k : PTm n) := rsum (rowBody cost) k (pairT i (pairT A C))

def estimate (A C i k : PTm n) :=
  sign (mass C k) ⋏ sign (energy A C i k) ⋏
    rationalLE (qnormSq (row groupEntry i k (pairT A C))) (multiply (mass C k) (energy A C i k))

ipra_subst mass
ipra_subst energy
ipra_subst estimate

theorem mass_at (C k : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term massBody k C ≐ qL1 (cell C k zero) := by
  ipra_eval [RationalFiniteSum.term,massBody]

theorem cost_at (A C i k : PTm n) :
    Γ ⊢[PRAAx] inst3 cost i k (pairT A C) ≐ multiply (qL1 (cell C k zero)) (qnormSq (cell A i k)) := by
  ipra_eval [cost]

theorem single (v w : PTm n) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul v w)) (multiply (qL1 w) (multiply (qL1 w) (qnormSq v))) :=
  rationalLE_congr ((multiply_commutative _ _).eqTrans (norm_multiply v w).eqSymm)
    (multiply_associative _ _ _)
    (multiply_monotone_right _ _ _ (norm_nonnegative v) (normSq_le_qL1_square w))

private theorem empty (A C i : PTm n) : Γ ⊢[PRAAx] estimate A C i zero := by
  have a := (RationalFiniteSum.sum_zero (Γ := Γ) massBody C).eqTrans scalar_zero_code.eqSymm
  have b := (RationalFiniteSum.sum_zero (Γ := Γ) (rowBody cost) (pairT i (pairT A C))).eqTrans scalar_zero_code.eqSymm
  have l := (qnormSq_congr (row_zero (Γ := Γ) groupEntry i (pairT A C))).eqTrans squared_norm_zero
  have r := (multiply_congr a b).eqTrans ((natCode_multiply zero zero).eqTrans (natCode_congr (zero_mul zero)))
  have z := natCode_nonnegative (Γ := Γ) zero
  exact .andI (sign_congr a.eqSymm z) (.andI (sign_congr b.eqSymm z)
    (rationalLE_congr l.eqSymm r.eqSymm (reflexive _)))

theorem more (A C i k : PTm n) (ih : Γ ⊢[PRAAx] estimate A C i k) :
    Γ ⊢[PRAAx] estimate A C i (succ k) := by
  let w := cell C k zero
  let v := cell A i k
  have hw := qL1_nonnegative (Γ := Γ) w
  have hv := sign_multiply _ _ hw (norm_nonnegative v)
  have a := (RationalFiniteSum.sum_succ (Γ := Γ) massBody k C).eqTrans
    (add_congr (.eqRefl _) (mass_at C k))
  have b := (RationalFiniteSum.sum_succ (Γ := Γ) (rowBody cost) k (pairT i (pairT A C))).eqTrans
    (add_congr (.eqRefl _) ((row_entry cost i k (pairT A C)).eqTrans (cost_at A C i k)))
  have l := (row_succ (Γ := Γ) groupEntry i k (pairT A C)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (group_entry_at A C i k))
  unfold estimate at ih
  ipra_rcases ih as ⟨hm,he,le⟩
  exact .andI (sign_congr a.eqSymm (sign_add _ _ hm hw)) (.andI (sign_congr b.eqSymm (sign_add _ _ he hv))
    (rationalLE_congr (qnormSq_congr l.eqSymm) (multiply_congr a.eqSymm b.eqSymm)
      (TerminalWeightedTriangle.step _ _ _ _ _ _ hm hw he hv le (single v w))))

theorem row_bound (A C i k : PTm n) : Γ ⊢[PRAAx] estimate A C i k := by
  have all : Γ ⊢[PRAAx] .all (estimate (Syn.shift A) (Syn.shift C) (Syn.shift i) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _,le_QF _ _⟩) [subst_estimate]
    · exact empty A C i
    · exact more _ _ _ _ Prf.hyp0
  ipra_simpa_inst [subst_estimate] using all.allE k

#print axioms row_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedRow

namespace LeanProofs.IPRA.Analysis.GaussianWeightedRow

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedRow
  (massBody cost mass energy estimate subst_mass subst_energy subst_estimate mass_at cost_at
    single more row_bound)

end LeanProofs.IPRA.Analysis.GaussianWeightedRow
